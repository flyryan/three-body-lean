module

public import ThreeBody.FlightScale

/-! # Interior restrictions and continuous extension of the radial data -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}

namespace Flight
variable (H : Flight D T P)
include H


lemma restrict (hs : S ∈ Ioo 0 T) : Flight D S P := by
  have h (u : ℝ) (hu : u ∈ Ioo 0 S) : u ∈ Ioo 0 T := ⟨hu.1,hu.2.trans hs.2⟩
  exact ⟨hs.1,H.x0,H.y0,H.xc.mono (Icc_subset_Icc_right hs.2.le),
    H.yc.mono (Icc_subset_Icc_right hs.2.le),
    (H.flow S hs).dv.continuousAt.continuousWithinAt.tendsto,
    (H.flow S hs).dw.continuousAt.continuousWithinAt.tendsto,fun _ hu => H.flow _ (h _ hu),
    fun u hu => H.rank u ⟨hu.1,hu.2.trans hs.2.le⟩⟩

lemma radial_zero : P.radial 0 = 0 := by simp [Path.radial,H.x0,H.y0]

lemma radial_cont : ContinuousOn P.radial (Icc 0 T) := by
  have hc := H.spent_cont.add (continuousOn_const (c := P.h D T) |>.mul continuousOn_id)
  apply hc.congr
  intro t _
  simp [Path.spent]

omit H in
lemma close_right {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo 0 T))
    (hl : Tendsto f (𝓝[<] T) (𝓝 (f T))) : ContinuousOn f (Ioc 0 T) := by
  intro t ht
  rcases ht.2.eq_or_lt with he|he
  · subst t
    have hh : ContinuousWithinAt f (Iic T) T := by
      rw [← insert_Iio,continuousWithinAt_insert_self]
      exact hl
    exact hh.mono Ioc_subset_Iic_self
  exact (hc.continuousAt (Ioo_mem_nhds ht.1 he)).continuousWithinAt

lemma tensor_cont :
    ContinuousOn (fun t => (P.tensor t).a) (Ioc 0 T) ∧
    ContinuousOn (fun t => (P.tensor t).b) (Ioc 0 T) ∧
    ContinuousOn (fun t => (P.tensor t).c) (Ioc 0 T) := by
  obtain ⟨ha,hb,hc⟩ := H.tensor_left
  exact ⟨close_right (fun _ h => (H.fan.jet h).da.continuousAt.continuousWithinAt) ha,
    close_right (fun _ h => (H.fan.jet h).db.continuousAt.continuousWithinAt) hb,
    close_right (fun _ h => (H.fan.jet h).dc.continuousAt.continuousWithinAt) hc⟩

end Flight

end ThreeBody
