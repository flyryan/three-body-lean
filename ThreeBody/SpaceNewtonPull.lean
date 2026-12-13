module

public import ThreeBody.Spatial

/-! # A global force difference estimate outside a ball -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

/-- Inversion in the unit sphere. -/
def invert (u : E) := (‖u‖^2)⁻¹ • u

lemma invert_size (hu : 0 < ‖u‖) : ‖invert u‖ = ‖u‖⁻¹ := by
  rw [invert,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp

lemma invert_dist (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    ‖invert u - invert v‖ = ‖u - v‖ / (‖u‖ * ‖v‖) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow,norm_sub_sq_real,norm_sub_sq_real,invert_size hu,invert_size hv]
  simp only [invert,real_inner_smul_left,real_inner_smul_right]
  field_simp
  ring

lemma invert_pull (u : E) : pull u = (‖u‖⁻¹ : ℝ) • invert u := by
  rw [pull,invert,smul_smul,←mul_inv,←pow_succ']

lemma inv_size_sub (hu : 0 < ‖u‖) (hv : 0 < ‖v‖) :
    |‖u‖⁻¹ - ‖v‖⁻¹| ≤ ‖u - v‖ / (‖u‖ * ‖v‖) := by
  rw [show ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) by field_simp,
    abs_div,abs_of_pos (mul_pos hu hv),abs_sub_comm]
  exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le u v) (by positivity)

/-- The factor 2 is uniform over pairs of vectors, even if the segment
joining them passes through the singularity. -/
theorem pull_lip (hd : 0 < d) (hu : d ≤ ‖u‖) (hv : d ≤ ‖v‖) :
    ‖pull u - pull v‖ ≤ 2 * ‖u-v‖ / d^3 := by
  have a := hd.trans_le hu
  have b := hd.trans_le hv
  have hq : ‖u - v‖ / (‖u‖ * ‖v‖) ≤ ‖u - v‖ / (d*d) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (mul_le_mul hu hv hd.le a.le)
  rw [invert_pull,invert_pull]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (‖u‖⁻¹ • invert v) _).trans
  rw [←smul_sub,←sub_smul,norm_smul,norm_smul,invert_size b,invert_dist a b,
    Real.norm_of_nonneg (inv_nonneg.mpr a.le),Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul (show ‖u‖⁻¹ ≤ d⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le hd hu) hq
    (by positivity) (by positivity)) (mul_le_mul ((inv_size_sub a b).trans hq)
      (show ‖v‖⁻¹ ≤ d⁻¹ by simpa only [one_div] using one_div_le_one_div_of_le hd hv)
      (by positivity) (by positivity))).trans ?_
  apply le_of_eq
  field_simp
  ring

end Newton

end ThreeBody.Space
