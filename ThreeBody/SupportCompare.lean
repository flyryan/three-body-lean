module

public import ThreeBody.SupportGauge

/-! # Strict comparison of initial distances without a rank assumption -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E} {R B : ℝ → Form}

namespace Support

def loss (D : Euler ι) (P : Path E) (R : ℝ → Form) (Q : Path E) (t : ℝ) :=
  D.defect (P.x t) (P.y t) (Q.x t) (Q.y t) +
    (‖(R t).X (Q.x t) (Q.y t) - Q.v t‖^2 + ‖(R t).Y (Q.x t) (Q.y t) - Q.w t‖^2)

def both (P : Path E) (R : ℝ → Form) (Q : Path E) (B : ℝ → Form) (t : ℝ) :=
  (P.radial t - (R t).Q (Q.x t) (Q.y t)) + (Q.radial t - (B t).Q (P.x t) (P.y t))

variable (H : Support D T P R) (G : Support D T Q B)
include H G

lemma loss_nonneg (ht : t ∈ Ico 0 T) : 0 ≤ loss D P R Q t :=
  add_nonneg (D.defect_nonneg (H.regular _ (Ico_subset_Icc_self ht))
    (G.regular _ (Ico_subset_Icc_self ht))) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem both_deriv (ht : t ∈ Ico 0 T) :
    HasDerivAt (both P R Q B) (loss D P R Q t + loss D Q B P t) t := by
  have hu := Ico_subset_Icc_self ht
  have ha := (H.jet _ ht).pair (G.flow t hu).dx (G.flow t hu).dy
  have hb := (G.jet _ ht).pair (H.flow t hu).dx (H.flow t hu).dy
  convert! ((H.radial_deriv hu).sub ha).add ((G.radial_deriv hu).sub hb) using 1
  simp only [loss,Euler.defect,Form.flow_eval,norm_sub_sq_real,Path.energy2]
  ring

theorem both_mono : MonotoneOn (both P R Q B) (Ico 0 T) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
  · exact fun _ ht => (H.both_deriv G ht).continuousAt.continuousWithinAt
  · rw [interior_Ico]
    exact fun _ hu => (H.both_deriv G (Ioo_subset_Ico_self hu)).differentiableAt.differentiableWithinAt
  rw [interior_Ico]
  intro u hu
  have ht := Ioo_subset_Ico_self hu
  rw [(H.both_deriv G ht).deriv]
  exact add_nonneg (H.loss_nonneg G ht) (G.loss_nonneg H ht)

theorem common_end (hm : Match P T Q T) (ht : t ∈ Ico 0 T) : both P R Q B t ≤ 0 := by
  have hh : Tendsto (both P R Q B) (𝓝[<] T) (𝓝 0) := by
    have hw := (H.end_difference G hm).add (G.end_difference H hm.symm)
    rw [add_zero] at hw
    exact hw
  apply ge_of_tendsto hh
  filter_upwards [Ioo_mem_nhdsLT ht.2] with u hu
  exact H.both_mono G ht ⟨ht.1.trans hu.1.le,hu.2⟩ hu.1.le

theorem lengths (hp : Rest P) (hq : Rest Q) (hm : Match P T Q T) (i : ι) :
    D.sep (Q.x 0) (Q.y 0) i = D.sep (P.x 0) (P.y 0) i := by
  have h0 : 0 ≤ both P R Q B 0 := by
    rw [both,hp.radial,hq.radial]
    exact add_nonneg (sub_nonneg.mpr (H.nonpos _ H.start _ _))
      (sub_nonneg.mpr (G.nonpos _ G.start _ _))
  have hl := (hasDerivAt_iff_tendsto_slope.mp (H.both_deriv G H.start)).mono_left
    (nhdsGT_le_nhdsNE 0)
  have hn : loss D P R Q 0 + loss D Q B P 0 ≤ 0 := by
    apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsGT H.time] with u hu
    rw [slope_def_field,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ((H.common_end G hm (Ioo_subset_Ico_self hu)).trans h0)) hu.1.le
  have ht := Ico_subset_Icc_self H.start
  apply D.lengths_eq (H.regular _ ht) (G.regular _ ht) _ i
  exact le_trans (le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    ((le_add_of_nonneg_right (G.loss_nonneg H H.start)).trans hn)

end Support

end ThreeBody.Brake
