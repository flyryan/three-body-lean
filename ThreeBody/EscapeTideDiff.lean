module

public import ThreeBody.EscapeTideRates

/-! # Quantitative first and second differences of the inverse-square field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {x y x' y' z w d : ℂ} {R B t : ℝ}

namespace Tide

lemma inverse_diff (hz : 0 < ‖z‖) (hw : 0 < ‖w‖)
    (hb : ‖z‖⁻¹ ≤ B) (hc : ‖w‖⁻¹ ≤ B) :
    |‖z‖⁻¹ - ‖w‖⁻¹| ≤ B^2 * ‖z-w‖ := by
  have hB := (inv_pos.mpr hz).le.trans hb
  rw [show ‖z‖⁻¹ - ‖w‖⁻¹ = (‖z‖⁻¹ * ‖w‖⁻¹) * (‖w‖-‖z‖) by field_simp,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖z‖⁻¹*‖w‖⁻¹),abs_sub_comm,sq]
  exact mul_le_mul (mul_le_mul hb hc (by positivity) hB) (abs_norm_sub_norm_le _ _)
    (abs_nonneg _) (by positivity)

lemma cube_diff (hz : 0 < ‖z‖) (hw : 0 < ‖w‖)
    (hb : ‖z‖⁻¹ ≤ B) (hc : ‖w‖⁻¹ ≤ B) :
    |(‖z‖⁻¹)^3 - (‖w‖⁻¹)^3| ≤ 3*B^4 * ‖z-w‖ := by
  have hB := (inv_pos.mpr hz).le.trans hb
  have h₁ : (‖z‖⁻¹)^2 + ‖z‖⁻¹*‖w‖⁻¹ + (‖w‖⁻¹)^2 ≤ 3*B^2 := by
    have ha := mul_le_mul hb hc (by positivity) hB
    linarith only [pow_le_pow_left₀ (inv_pos.mpr hz).le hb 2,
      pow_le_pow_left₀ (inv_pos.mpr hw).le hc 2,ha]
  rw [show (‖z‖⁻¹)^3 - (‖w‖⁻¹)^3 =
    (‖z‖⁻¹-‖w‖⁻¹)*((‖z‖⁻¹)^2 + ‖z‖⁻¹*‖w‖⁻¹ + (‖w‖⁻¹)^2) by ring,
    abs_mul,abs_of_nonneg (show 0 ≤ (‖z‖⁻¹)^2 + ‖z‖⁻¹*‖w‖⁻¹ + (‖w‖⁻¹)^2 by positivity)]
  exact (mul_le_mul (inverse_diff hz hw hb hc) h₁ (by positivity) (by positivity)).trans_eq
    (by ring)

lemma bound (hz : 0 < ‖z‖) (hb : ‖z‖⁻¹ ≤ B) (d : ℂ) :
    ‖rate z d‖ ≤ 4*B^3*‖d‖ := by
  rw [rate,norm_smul_of_nonneg (by positivity : 0 ≤ (‖z‖⁻¹)^3)]
  have hB := (inv_pos.mpr hz).le.trans hb
  exact (mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hz).le hb 3) (response_bound hz d)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

lemma difference (hz : 0 < ‖z‖) (hw : 0 < ‖w‖)
    (hb : ‖z‖⁻¹ ≤ B) (hc : ‖w‖⁻¹ ≤ B) (d : ℂ) :
    ‖rate z d - rate w d‖ ≤ 24*B^4*‖z-w‖*‖d‖ := by
  have hB := (inv_pos.mpr hz).le.trans hb
  have hr : ‖response z d - response w d‖ ≤ 6*(2*B*‖z-w‖)*‖d‖ := by
    refine (response_diff hz hw d).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (axis_diff hz hw hb)
      (by norm_num)) (norm_nonneg _)
  have he : rate z d - rate w d = ((‖z‖⁻¹)^3 - (‖w‖⁻¹)^3) • response z d +
      (‖w‖⁻¹)^3 • (response z d - response w d) := by
    rw [rate,rate,sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,norm_smul_of_nonneg (by positivity : 0 ≤ (‖w‖⁻¹)^3)]
  have h₁ := mul_le_mul (cube_diff hz hw hb hc) (response_bound hz d)
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hw).le hc 3) hr
    (norm_nonneg _) (by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma inv_le (hr : 0 < R) (hz : R/2 ≤ ‖z‖) : ‖z‖⁻¹ ≤ 2/R := by
  rw [← one_div]
  exact (one_div_le_one_div_of_le (half_pos hr) hz).trans_eq (by ring)

lemma rate_bound (hr : 0 < R) (hz : R/2 ≤ ‖z‖) (d : ℂ) :
    ‖rate z d‖ ≤ 32/R^3 * ‖d‖ :=
  (bound ((half_pos hr).trans_le hz) (inv_le hr hz) d).trans_eq (by ring)

lemma rate_diff (hr : 0 < R) (hz : R/2 ≤ ‖z‖) (hw : R/2 ≤ ‖w‖) (d : ℂ) :
    ‖rate z d - rate w d‖ ≤ 384/R^4 * ‖z-w‖ * ‖d‖ :=
  (difference ((half_pos hr).trans_le hz) ((half_pos hr).trans_le hw)
    (inv_le hr hz) (inv_le hr hw) d).trans_eq (by ring)

end Tide

end ThreeBody.Release.Escape
