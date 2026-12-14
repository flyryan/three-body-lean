module

public import ThreeBody.SpatialBurrauConicRates

/-! # An integrable bound on the changing orbital elements -/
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

lemma radius_speed (h : Corridor P s) (hs : 0 ≤ s)
    (he : masses.energyOf P Z ≤ -12) : ‖pair P‖*‖pair Z‖ ≤ 6 := by
  have hp : 0 < ‖pair P‖ := by linarith only [h.lower]
  have hb := energy_bound h.upper (by linarith only [hs,h.distance]) he
  rw [le_div_iff₀ hp] at hb
  have hc : ‖pair P‖*‖pair Z‖^2 ≤ 18 := by linarith only [hb,hp]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq ‖pair P‖,mul_assoc]
  exact (mul_le_mul h.upper hc (by positivity) (by norm_num)).trans (by norm_num)

lemma drift_le (x y W : E) :
    ‖drift x y W‖ ≤ (4/9)*(‖x‖*‖y‖)*‖W‖ := by
  unfold drift
  apply (norm_sub_le _ _).trans
  apply (add_le_add_left (norm_sub_le _ _) _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<9),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm y W) (norm_nonneg x),
    mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x W) (norm_nonneg y),
    mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x y) (norm_nonneg W)]

lemma changes (h : Corridor P s) (hs : 0 ≤ s)
    (he : masses.energyOf P Z ≤ -12) :
    ‖moment (pair P) (tide P)‖ ≤ 48/(28+s)^3 ∧
    ‖drift (pair P) (pair Z) (tide P)‖ ≤ 48/(28+s)^3 := by
  have hw := h.tidal hs
  have ht : 4*‖tide P‖ ≤ 48/(28+s)^3 := by
    rw [show (48:ℝ) = 4*12 by norm_num,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  refine ⟨(moment_le _ _).trans ((mul_le_mul_of_nonneg_right
    (show ‖pair P‖ ≤ 4 by linarith only [h.upper]) (norm_nonneg _)).trans ht),
    (drift_le _ _ _).trans ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans ht)⟩
  linarith only [radius_speed h hs he]

end Burrau

end ThreeBody.Space
