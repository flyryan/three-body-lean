module

public import ThreeBody.TiltGeometry

/-! # How the two outer distances determine the angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

lemma mu_radius (M : Masses) (Q : Bodies E) : combined M * radius M Q = ‖y M Q‖ :=
  mul_div_cancel₀ _ (combined_pos M).ne'

lemma left_diff (M : Masses) (Q : Bodies E) :
    |radius M Q - left Q| ≤ ‖x Q‖ := by
  have h := abs_norm_sub_norm_le (y M Q) (combined M • (Q.1-Q.2.1))
  have he : y M Q - combined M • (Q.1-Q.2.1) = -(M.m₃ • x Q) := by
    unfold y combined;abel
  rw [he,norm_neg,norm_smul,norm_smul,Real.norm_of_nonneg (combined_pos M).le,
    Real.norm_of_nonneg M.h₃.le,norm_sub_rev Q.1 Q.2.1,← mu_radius,← mul_sub,
    abs_mul,abs_of_pos (combined_pos M)] at h
  apply le_of_mul_le_mul_left _ (combined_pos M)
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left M.h₂.le) (norm_nonneg _))

lemma right_diff (M : Masses) (Q : Bodies E) :
    |radius M Q - right Q| ≤ ‖x Q‖ := by
  have h := abs_norm_sub_norm_le (y M Q) (combined M • (Q.1-Q.2.2))
  have he : y M Q - combined M • (Q.1-Q.2.2) = M.m₂ • x Q := by
    unfold y combined x rightGap;module
  rw [he,norm_smul,norm_smul,Real.norm_of_nonneg (combined_pos M).le,
    Real.norm_of_nonneg M.h₂.le,norm_sub_rev Q.1 Q.2.2,← mu_radius,← mul_sub,
    abs_mul,abs_of_pos (combined_pos M)] at h
  apply le_of_mul_le_mul_left _ (combined_pos M)
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right M.h₃.le) (norm_nonneg _))

lemma dot_eq (M : Masses) (hq : triangle Q) :
    ⟪x Q,y M Q⟫ = ‖x Q‖ * ‖y M Q‖ * cosine M Q :=
  (mul_div_cancel₀ _ (mul_pos (inner_pos hq) (outer_pos M hq)).ne').symm

lemma area_eq_sine (M : Masses) (hq : triangle Q) :
    √(area2 (x Q) (y M Q)) = ‖x Q‖ * ‖y M Q‖ * sine M Q :=
  (mul_div_cancel₀ _ (mul_pos (inner_pos hq) (outer_pos M hq)).ne').symm

lemma squared_diff (M : Masses) (hq : triangle Q) :
    left Q ^ 2 - right Q ^ 2 =
      ‖x Q‖ * (2 * radius M Q * cosine M Q + asymmetry M * ‖x Q‖) := by
  have hd := Axis.projection M Q
  rw [dot_eq M hq,← mu_radius] at hd
  have hm := combined_pos M
  change _ = combined M * (left Q ^ 2 - right Q ^ 2) + (M.m₂-M.m₃)*‖x Q‖^2 at hd
  unfold asymmetry
  field_simp
  linear_combination -hd

lemma scaled_diff (M : Masses) (hq : triangle Q) (e : ℝ) :
    (e * left Q)^2 - (e * right Q)^2 =
      e * ‖x Q‖ * (2 * (e * radius M Q) * cosine M Q + asymmetry M * (e * ‖x Q‖)) := by
  rw [mul_pow,mul_pow,← mul_sub,squared_diff M hq]
  ring

end Far

end ThreeBody.Release
