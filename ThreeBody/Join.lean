module

public import ThreeBody.FiniteEnd
public import ThreeBody.Energy

/-! # Regular terminal states and pasting two classical solutions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {a b t : ℝ}

lemma primitive_end {f g : ℝ → F} (hab : a < b)
    (hd : ∀ u ∈ Ico a b, HasDerivAt f (g u) u) (hg : ContinuousOn g (Icc a b)) :
    ∃ l, Tendsto f (𝓝[<] b) (𝓝 l) := by
  have hp : ContinuousOn (fun u => ∫ v in a..u, g v) (Icc a b) := by
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval (by rw [uIcc_of_le hab.le]; exact hg.integrableOn_Icc)
  refine ⟨_,((end_tendsto hab hp).const_add (f a)).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT hab] with u hu
  have hs : Icc a u ⊆ Ico a b := fun _ hv => ⟨hv.1,hv.2.trans_lt hu.2⟩
  have hsu : uIcc a u ⊆ Ico a b := by rwa [uIcc_of_le hu.1.le]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => hd v (hsu hv)) (hg.mono (hsu.trans Ico_subset_Icc_self)).intervalIntegrable
  rw [he,add_sub_cancel]

/-- A single removed time is harmless when the state and its proposed
derivative are continuous. The proof uses the fundamental theorem on both sides. -/
lemma fill_derivative {f g : ℝ → F} (ht : t ∈ Ioo a b)
    (hf : ContinuousOn f (Ioo a b)) (hg : ContinuousOn g (Ioo a b))
    (hd : ∀ u ∈ Ioo a b, u ≠ t → HasDerivAt f (g u) u) :
    HasDerivAt f (g t) t := by
  have hh := intervalIntegral.integral_hasDerivAt_right (a := t)
    (IntervalIntegrable.refl (f := g) (a := t) (μ := volume))
    (hg.stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hg.continuousAt (isOpen_Ioo.mem_nhds ht))
  apply (hh.const_add (f t)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  have he : (∫ v in t..u, g v) = f u - f t := by
    rcases le_total t u with h|h
    · have hs : Icc t u ⊆ Ioo a b := fun _ hv => ⟨ht.1.trans_le hv.1,hv.2.trans_lt hu.2⟩
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (hf.mono hs)
        (fun v hv => hd v (hs (Ioo_subset_Icc_self hv)) hv.1.ne')
      exact (hg.mono (show uIcc t u ⊆ Ioo a b by rwa [uIcc_of_le h])).intervalIntegrable
    · have hs : Icc u t ⊆ Ioo a b := fun _ hv => ⟨hu.1.trans_le hv.1,hv.2.trans_lt ht.2⟩
      rw [intervalIntegral.integral_symm,← neg_sub (f t)]
      congr 1
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h (hf.mono hs)
        (fun v hv => hd v (hs (Ioo_subset_Icc_self hv)) hv.2.ne)
      exact (hg.mono (show uIcc u t ⊆ Ioo a b by rwa [uIcc_of_le h])).intervalIntegrable
  rw [he,add_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P : Path E} {T : ℝ} {ι : Type*} [Fintype ι] {D : Euler ι}

def Euler.Path.ofState (f : ℝ → Phase E) : Path E :=
  ⟨fun t => (f t).1.1,fun t => (f t).1.2,fun t => (f t).2.1,fun t => (f t).2.2⟩

lemma regular_smooth (D : Euler ι) {p : Phase E} (hr : D.Regular p.1.1 p.1.2) :
    ContDiffAt ℝ 1 (D.field 0 1) p := by
  apply D.vector_smooth
  intro i
  rw [Euler.distSq,zero_add]
  exact sq_pos_of_pos (hr i)

namespace Motion
variable [CompleteSpace E] (H : Motion D T P)
include H

lemma terminal_state (hr : D.Regular (P.x T) (P.y T)) :
    ∃ v w, Tendsto P.state (𝓝[<] T) (𝓝 ((P.x T,P.y T),(v,w))) := by
  obtain ⟨a,ha,haT⟩ := exists_between H.time
  have hs : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.le
  let q (t : ℝ) : Phase E := ((P.x t,P.y t),(0,0))
  have hc : ContinuousOn q (Icc a T) :=
    ((H.xc.mono hs).prodMk (H.yc.mono hs)).prodMk continuousOn_const
  have hf : ContinuousOn (fun t => D.field 0 1 (q t)) (Icc a T) := by
    intro t ht
    have hh : D.Regular (q t).1.1 (q t).1.2 := by
      rcases ht.2.eq_or_lt with h|h
      · subst t; exact hr
      · exact H.reg t ⟨ha.trans_le ht.1,h⟩
    exact (regular_smooth D hh).continuousAt.comp_continuousWithinAt (hc t ht)
  have hi : Ico a T ⊆ Ioo 0 T := fun _ ht => ⟨ha.trans_le ht.1,ht.2⟩
  obtain ⟨v,hv⟩ := primitive_end (f := P.v) haT (fun t ht => by
    simpa only [q,Euler.field,D.matrix_zero] using H.dv t (hi ht)) hf.snd.fst
  obtain ⟨w,hw⟩ := primitive_end (f := P.w) haT (fun t ht => by
    simpa only [q,Euler.field,D.matrix_zero] using H.dw t (hi ht)) hf.snd.snd
  exact ⟨v,w,((end_tendsto H.time H.xc).prodMk_nhds
    (end_tendsto H.time H.yc)).prodMk_nhds (hv.prodMk_nhds hw)⟩

end Motion

end ThreeBody
