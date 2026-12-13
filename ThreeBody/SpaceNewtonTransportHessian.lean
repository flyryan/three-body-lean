module

public import ThreeBody.SpaceNewtonTransportJacobian

/-! # Sharp operator bounds for the first two force derivatives. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}

lemma dot_bound (u v : E) : 0 ≤ ‖v‖^2 * ‖u‖^2 - ⟪u,v⟫^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u v) 2
  rw [sq_abs,mul_pow,mul_comm] at h
  exact sub_nonneg.mpr h

lemma orthogonal_bound (u v : E) :
    ‖(‖u‖^2:ℝ) • v - (3*⟪u,v⟫) • u‖ ≤ 2*‖v‖*‖u‖^2 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm u v,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith only [mul_nonneg (sq_nonneg ‖u‖) (dot_bound u v)]

lemma variation_bound (hd : 0 < d) (hu : d ≤ ‖u‖) (v : E) :
    ‖variation u v‖ ≤ 2*‖v‖/d^3 := by
  have hp := hd.trans_le hu
  apply le_trans (b := 2*‖v‖/‖u‖^3) _ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hd.le hu _))
  have he : (‖u‖^5:ℝ) • variation u v = (‖u‖^2:ℝ) • v - (3*⟪u,v⟫) • u := by
    rw [variation,smul_sub,smul_smul,smul_smul]
    congr 2 <;> field_simp
  have hn := orthogonal_bound u v
  rw [←he,norm_smul,Real.norm_of_nonneg (by positivity)] at hn
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < ‖u‖^2 by positivity)
  exact (by ring : ‖variation u v‖ * ‖u‖^3 * ‖u‖^2 = ‖u‖^5 * ‖variation u v‖).trans_le hn

lemma second_bound (u v : E) :
    ‖(15*⟪u,v⟫^2-3*‖v‖^2*‖u‖^2) • u - (6*⟪u,v⟫*‖u‖^2) • v‖ ≤
      6*‖v‖^2*‖u‖^3 := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  have h := mul_nonneg (dot_bound u v)
    (show 0 ≤ 9*‖u‖^2*(3*‖v‖^2*‖u‖^2+5*⟪u,v⟫^2) by positivity)
  linarith only [h]

lemma curvature_bound (hd : 0 < d) (hu : d ≤ ‖u‖) (v : E) :
    ‖curvature u v‖ ≤ 6*‖v‖^2/d^4 := by
  have hp := hd.trans_le hu
  apply le_trans (b := 6*‖v‖^2/‖u‖^4) _ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hd.le hu _))
  have he : (‖u‖^7:ℝ) • curvature u v =
      (15*⟪u,v⟫^2-3*‖v‖^2*‖u‖^2) • u - (6*⟪u,v⟫*‖u‖^2) • v := by
    rw [curvature,smul_sub,smul_smul,smul_smul]
    congr 2 <;> field_simp
  have hn := second_bound u v
  rw [←he,norm_smul,Real.norm_of_nonneg (by positivity)] at hn
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < ‖u‖^3 by positivity)
  exact (by ring : ‖curvature u v‖ * ‖u‖^4 * ‖u‖^3 = ‖u‖^7 * ‖curvature u v‖).trans_le hn

end Transport

end Newton

end ThreeBody.Space
