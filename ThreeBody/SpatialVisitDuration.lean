module

public import ThreeBody.SpatialTimingInputs

/-! # Measuring the total time that any pair spends inside the band -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

open MeasureTheory

variable {F : ℝ → Triple3} {s e : ℝ} {ms : List Report} {ws : Fin ms.length → Surface.Ports}
  {arr τ dep : Fin ms.length → ℝ}

theorem close_union (hp : Surface.Profile F s e ms ws arr τ dep) :
    CloseTimes F s e = ⋃ i, Ioo (arr i) (dep i) := by
  ext x
  constructor
  · rintro ⟨hx,p,hp'⟩
    obtain ⟨i,_,hxi⟩ := (hp.inside x (Ioo_subset_Icc_self hx) p).mp hp'
    exact Set.mem_iUnion.mpr ⟨i,hxi⟩
  intro hx
  obtain ⟨i,hxi⟩ := Set.mem_iUnion.mp hx
  have h : x ∈ Ioo s e :=
    ⟨(hp.times i).1.trans hxi.1,hxi.2.trans (hp.times i).2.2.2⟩
  exact ⟨h,(ms.get i).label,(hp.inside x (Ioo_subset_Icc_self h) _).mpr ⟨i,rfl,hxi⟩⟩

theorem separate (hp : Surface.Profile F s e ms ws arr τ dep) :
    Pairwise (Function.onFun Disjoint (fun i => Ioo (arr i) (dep i))) := by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with h|h
  · exact hy.1.not_ge (hx.2.trans (hp.apart i j h)).le
  exact hx.1.not_ge (hy.2.trans (hp.apart j i h)).le

/-- Total ordinary time for which any pair is strictly below the cutoff. -/
noncomputable def duration (F : ℝ → Triple3) (s e : ℝ) :=
  volume.real (CloseTimes F s e)

theorem duration_eq (hp : Surface.Profile F s e ms ws arr τ dep) :
    duration F s e = ∑ i, (dep i - arr i) := by
  have hf : ∀ i, volume (Ioo (arr i) (dep i)) ≠ ⊤ := by
    intro i
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  rw [duration,close_union hp,measureReal_iUnion_fintype (separate hp)
    (fun _ => measurableSet_Ioo) hf]
  exact Finset.sum_congr rfl (fun i _ => Real.volume_real_Ioo_of_le (hp.span i).le)

end Newton.Extended

end ThreeBody.Space
