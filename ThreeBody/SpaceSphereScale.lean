module

public import ThreeBody.SpaceSphereBound

/-! # The quadratic and quartic factors under homogeneous scaling -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma B_smul (a b : ℝ) (u w : U) : B (a • u) (b • w) = (a*b) • B u w := by
  rw [B,B,L_smul,L_smul_right]
  module

lemma r₁_smul (a : ℝ) (p : Phase) : r₁ (a • p) = a^2 * r₁ p := by
  change ‖a • p.1.1‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

lemma b₁_smul (a : ℝ) (p : Phase) : b₁ (a • p) = a^2 • b₁ p := by
  rw [pow_two]
  exact B_smul _ _ _ _

lemma hd₁_scale (M : Masses) (a : ℝ) (p : Phase) : hd₁ M a (a • p) = a^2 * d₁ M p := by
  change α₁ M * ‖a • p.2.1‖^2/8 - a^2*c₁ M = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,d₁]
  ring

lemma r₂_smul (a : ℝ) (p : Phase) : r₂ (a • p) = a^2 * r₂ p := by
  change ‖a • p.1.2.1‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

lemma b₂_smul (a : ℝ) (p : Phase) : b₂ (a • p) = a^2 • b₂ p := by
  rw [pow_two]
  exact B_smul _ _ _ _

lemma hd₂_scale (M : Masses) (a : ℝ) (p : Phase) : hd₂ M a (a • p) = a^2 * d₂ M p := by
  change α₂ M * ‖a • p.2.2.1‖^2/8 - a^2*c₂ M = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,d₂]
  ring

lemma r₃_smul (a : ℝ) (p : Phase) : r₃ (a • p) = a^2 * r₃ p := by
  change ‖a • p.1.2.2‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

lemma b₃_smul (a : ℝ) (p : Phase) : b₃ (a • p) = a^2 • b₃ p := by
  rw [pow_two]
  exact B_smul _ _ _ _

lemma hd₃_scale (M : Masses) (a : ℝ) (p : Phase) : hd₃ M a (a • p) = a^2 * d₃ M p := by
  change α₃ M * ‖a • p.2.2.2‖^2/8 - a^2*c₃ M = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,d₃]
  ring

lemma R_smul (a : ℝ) (p : Phase) : R (a • p) = a^2 * R p := by
  rw [R,R,r₁_smul,r₂_smul,r₃_smul]
  ring

lemma vol_smul (a : ℝ) (p : Phase) : vol (a • p) = a^6 * vol p := by
  rw [vol,vol,r₁_smul,r₂_smul,r₃_smul]
  ring

lemma D₁_scale (M : Masses) (a : ℝ) (p : Phase) :
    D₁ M (a • p) = a^4 • D₁ M p := by
  rw [D₁,D₁,r₂_smul,r₃_smul,b₂_smul,b₃_smul]
  module

lemma hA₁_scale (M : Masses) (e a : ℝ) (p : Phase) :
    hA₁ M e a (a • p) = a^4 * A₁ M e p := by
  rw [hA₁,A₁,r₂_smul,r₃_smul,b₂_smul,b₃_smul,hd₂_scale,hd₃_scale,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma D₂_scale (M : Masses) (a : ℝ) (p : Phase) :
    D₂ M (a • p) = a^4 • D₂ M p := by
  rw [D₂,D₂,r₃_smul,r₁_smul,b₃_smul,b₁_smul]
  module

lemma hA₂_scale (M : Masses) (e a : ℝ) (p : Phase) :
    hA₂ M e a (a • p) = a^4 * A₂ M e p := by
  rw [hA₂,A₂,r₃_smul,r₁_smul,b₃_smul,b₁_smul,hd₃_scale,hd₁_scale,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma D₃_scale (M : Masses) (a : ℝ) (p : Phase) :
    D₃ M (a • p) = a^4 • D₃ M p := by
  rw [D₃,D₃,r₁_smul,r₂_smul,b₁_smul,b₂_smul]
  module

lemma hA₃_scale (M : Masses) (e a : ℝ) (p : Phase) :
    hA₃ M e a (a • p) = a^4 * A₃ M e p := by
  rw [hA₃,A₃,r₁_smul,r₂_smul,b₁_smul,b₂_smul,hd₁_scale,hd₂_scale,
    real_inner_smul_left,real_inner_smul_right]
  ring


end ThreeBody.Space
