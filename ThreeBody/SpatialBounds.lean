module

public import ThreeBody.SpatialScale

/-! # Unit bounds for the phase velocity, the inverse perimeter and the physical clock -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma scale_le (h : k^2 ≤ sizeSq (field M e p) + (leak M e p)^2 + (vol p)^2) :
    β M e p * k ≤ 1 := by
  apply (inv_mul_le_iff₀ (weight_pos M e p)).mpr
  rw [mul_one,weight]
  linarith only [h,sq_nonneg (k-1/2)]

lemma flow_le (M : Masses) (e : ℝ) (p : Phase) : ‖flow M e p‖ ≤ 1 := by
  rw [flow,norm_smul,Real.norm_of_nonneg (β_pos _ _ _).le]
  apply scale_le
  linarith only [norm_square_le (field M e p),sq_nonneg (leak M e p),sq_nonneg (vol p)]

lemma leak_le (M : Masses) (e : ℝ) (p : Phase) : ‖β M e p * leak M e p‖ ≤ 1 := by
  rw [norm_mul,Real.norm_of_nonneg (β_pos _ _ _).le,Real.norm_eq_abs]
  apply scale_le
  rw [sq_abs]
  linarith only [sizeSq_nonneg (field M e p),sq_nonneg (vol p)]

lemma tick_le (M : Masses) (e : ℝ) (p : Phase) : tick M e p ≤ 1 := by
  apply scale_le
  linarith only [sizeSq_nonneg (field M e p),sq_nonneg (leak M e p)]

lemma tick_nn (M : Masses) (e : ℝ) (p : Phase) : 0 ≤ tick M e p :=
  mul_nonneg (β_pos _ _ _).le (vol_nonneg _)

lemma tick_pos (M : Masses) (e : ℝ) (p : Phase) : 0 < tick M e p ↔ 0 < vol p :=
  mul_pos_iff_of_pos_left (β_pos _ _ _)

def along (M : Masses) (e k : ℝ) (p : Phase) := k • flow M e p

lemma along_smooth (M : Masses) (e k : ℝ) (hp : 0 < R p) :
    ContDiffAt ℝ 1 (along M e k) p :=
  by
    have hh := flow_smooth M e hp
    unfold along
    fun_prop

lemma along_le (M : Masses) (e : ℝ) (hk : ‖k‖ ≤ 1) (p : Phase) : ‖along M e k p‖ ≤ 1 := by
  rw [along,norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hk).trans (flow_le _ _ _)

lemma along_leak (h : HasDerivAt z (along M e k (z t)) t) (hr : 0 < R (z t)) :
    HasDerivAt (fun s => (R (z s))⁻¹) (k * (β M e (z t) * leak M e (z t))) t := by
  rw [along,flow,smul_smul] at h
  rw [← mul_assoc]
  exact leak_deriv h hr

lemma unit_variation {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : ℝ → A} (ht : 0 ≤ T) (hf : ∀ s ∈ Icc 0 T, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ 1) : ‖f T - f 0‖ ≤ T := by
  have hh := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hf s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (fun s hs => hg s (Ico_subset_Icc_self hs)) T (right_mem_Icc.mpr ht)
  rwa [sub_zero,one_mul] at hh

end ThreeBody.Space
