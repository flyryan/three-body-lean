module

public import ThreeBody.SpatialBurrauAnomalyMotion

/-! # Uniform bounds on the tidal errors in the anomaly equations -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

namespace Anomaly
variable {u v : ℝ → E} {N : E}

lemma Bound.driftK_le (h : Bound x y) (W : E) :
    |driftK x y W| ≤ 32*‖W‖ := by
  rw [driftK,abs_div,abs_neg,abs_of_pos h.scale_pos,div_le_iff₀ h.scale_pos]
  apply (abs_real_inner_le_norm _ _).trans
  linarith only [mul_le_mul_of_nonneg_right h.scale_lower (norm_nonneg W),
    mul_le_mul_of_nonneg_right h.speeds.1 (norm_nonneg W),norm_nonneg W]

lemma Bound.ratio_le (h : Bound x y) (W : E) :
    |driftK x y W/scale x y| ≤ 10*‖W‖ := by
  rw [abs_div,abs_of_pos h.scale_pos,div_le_iff₀ h.scale_pos]
  linarith only [h.driftK_le W,mul_le_mul_of_nonneg_right h.scale_lower (norm_nonneg W),
    norm_nonneg W]

lemma Bound.driftC_le (h : Bound x y) (W : E) :
    ‖driftC x y W‖ ≤ 2*‖W‖ := by
  apply (norm_sub_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<9)]
  linarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x W) (norm_nonneg y),
    mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) (norm_nonneg W),
    mul_le_mul_of_nonneg_right h.speeds.2.2.1 (norm_nonneg W),norm_nonneg W]

lemma Bound.driftS_le (h : Bound x y) (W : E) :
    ‖driftS x y W‖ ≤ 11*‖W‖ := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (div_pos (mul_pos h.scale_pos h.pos) (by norm_num : (0:ℝ)<9))]
  have hd := mul_le_mul (h.ratio_le W) h.unit.2.1 (norm_nonneg _) (by positivity)
  linarith only [hd,mul_le_mul_of_nonneg_right h.speeds.2.2.2 (norm_nonneg W),norm_nonneg W]

lemma Bound.driftQ_le (h : Bound x y) (W : E) :
    |driftQ x y W| ≤ 11*‖W‖ := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (div_pos h.scale_pos (by norm_num : (0:ℝ)<9))]
  have hd := mul_le_mul (h.ratio_le W) h.unit.2.2 (abs_nonneg _) (by positivity)
  linarith only [hd,mul_le_mul_of_nonneg_right h.speeds.2.2.2 (norm_nonneg W),norm_nonneg W,
    mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x W) h.scale_pos.le]

lemma Bound.drift_le (h : Bound x y) (W : E) :
    ‖drift x y W‖ ≤ 4*‖W‖ := by
  linarith only [Burrau.drift_le x y W,
    mul_le_mul_of_nonneg_right h.speeds.2.2.1 (norm_nonneg W),norm_nonneg W]

end Anomaly

end Burrau

end ThreeBody.Space
