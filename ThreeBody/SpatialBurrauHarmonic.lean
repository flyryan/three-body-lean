module

public import ThreeBody.SpatialBurrauAnomaly

/-! # Uniform sizes and two identities avoiding a choice of periapsis -/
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

lemma Bound.energy_id (h : Bound x y) :
    (scale x y^2+‖y‖^2)*‖x‖ = 18 := by
  rw [h.sq,sub_add_cancel,div_mul_cancel₀ _ h.pos.ne']

lemma Bound.speeds (h : Bound x y) :
    ‖y‖ ≤ 108 ∧ scale x y ≤ 108 ∧ ‖x‖*‖y‖ ≤ 6 ∧ scale x y*‖x‖ ≤ 6 := by
  have ha : (scale x y^2+‖y‖^2)*(1/648) ≤ 18 :=
    (mul_le_mul_of_nonneg_left h.lower.le (by positivity)).trans h.energy_id.le
  have hb : (scale x y^2+‖y‖^2)*‖x‖^2 ≤ 36 := by
    rw [pow_two ‖x‖,←mul_assoc,h.energy_id]
    linarith only [h.upper]
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by norm_num)
  · linarith only [ha,sq_nonneg (scale x y)]
  · linarith only [ha,sq_nonneg ‖y‖]
  · rw [mul_pow]
    linarith only [hb,mul_nonneg (sq_nonneg (scale x y)) (sq_nonneg ‖x‖)]
  rw [mul_pow]
  linarith only [hb,mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg ‖x‖)]

lemma Bound.cos_norm (h : Bound x y) :
    ‖cosPart x y‖^2 + offset x y ^2 = 1 := by
  have hp := h.pos
  rw [cosPart,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,
    norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  unfold offset
  simp only [div_pow,mul_pow,h.sq]
  field_simp
  ring

lemma Bound.sin_norm (h : Bound x y) :
    ‖sinPart x y‖^2 + (1-scale x y^2*‖x‖/9)^2 = 1 := by
  rw [sinPart,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (scale x y^2*‖x‖/81)*h.energy_id

lemma Bound.unit (h : Bound x y) :
    ‖cosPart x y‖ ≤ 1 ∧ ‖sinPart x y‖ ≤ 1 ∧ |offset x y| ≤ 1 := by
  refine ⟨?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by norm_num)
  · linarith only [h.cos_norm,sq_nonneg (offset x y)]
  · linarith only [h.sin_norm,sq_nonneg (1-scale x y^2*‖x‖/9)]
  rw [sq_abs]
  linarith only [h.cos_norm,sq_nonneg ‖cosPart x y‖]

lemma Bound.translate (h : Bound x y) :
    ecc x y = cosPart x y - (scale x y^2/9) • x := by
  have hp := h.pos
  rw [ecc,cosPart,h.sq]
  ext i
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

lemma Bound.ecc_cos (h : Bound x y) :
    ⟪ecc x y,cosPart x y⟫ = 1-scale x y^2*‖x‖/9 := by
  rw [h.translate,inner_sub_left,real_inner_self_eq_norm_sq,real_inner_smul_left,
    show ‖cosPart x y‖^2 = 1-offset x y^2 by linarith only [h.cos_norm],
    cosPart,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hp := h.pos
  unfold offset
  field_simp
  ring

lemma Bound.ecc_sin (h : Bound x y) :
    ⟪ecc x y,sinPart x y⟫ = -offset x y := by
  have hp := h.pos
  rw [ecc,sinPart,real_inner_smul_right,inner_sub_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  unfold offset
  field_simp
  ring

end Anomaly

end Burrau

end ThreeBody.Space
