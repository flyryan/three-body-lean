module

public import ThreeBody.SpaceFlyoutField

/-! # A sufficient energy inequality for confining the pair. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

lemma kinetic_identity (M : Masses) (Z : Triple3) :
    M.spread Z = innerMass M * ‖pair Z‖^2 + outerMass M * ‖offset M Z‖^2 := by
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  change _ * ‖Z.2.1-Z.1‖^2 + _ * ‖pair Z‖^2 + _ * ‖Z.2.2-Z.1‖^2 = _
  rw [norm_sub_rev Z.2.1,first M,norm_sub_rev Z.2.2,second M]
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,innerMass,outerMass,left,right]
  have hn := M.total_pos
  have hm := add_pos M.h₂ M.h₃
  field_simp
  unfold Masses.total
  ring

lemma weighted_identity (M : Masses) (a b : ℝ) :
    M.G*M.m₁*M.m₂/a + M.G*M.m₁*M.m₃/b =
      outerMass M * (M.G * M.total) * (left M / a + right M / b) := by
  have h : outerMass M * (M.G * M.total) = M.G*M.m₁*(M.m₂+M.m₃) := by
    have hp := M.total_pos
    unfold outerMass
    field_simp
  rw [h,mul_add,←mul_div_assoc,←mul_div_assoc, mul_assoc (M.G*M.m₁) _ (left M),
      mul_assoc (M.G*M.m₁) _ (right M),left_mul,right_mul]

lemma Room.binding (h : Room M L P) :
    M.binding P ≤ M.G*M.m₂*M.m₃/‖pair P‖ + outerMass M * (factor M / ‖offset M P‖) := by
  have hi := mul_le_mul_of_nonneg_left h.average
    (mul_nonneg (outer_pos M).le (mul_pos M.grav M.total_pos).le)
  rw [←weighted_identity] at hi
  unfold Masses.binding factor pair
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

/-- Energy available to confine the two inner masses after reserving the
specified radial speed for A. -/
def budget (M : Masses) (v e : ℝ) := outerMass M*v^2/2 - e

lemma Room.energy (h : Room M L P) (he : M.energyOf P Z ≤ e)
    (hc : v^2 ≤ credit M P Z) :
    innerMass M * ‖pair Z‖^2 / 2 + budget M v e ≤ M.G*M.m₂*M.m₃/‖pair P‖ := by
  have hv : (speed M P Z)^2 ≤ ‖offset M Z‖^2 := by
    unfold speed
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Early.projection _ (offset M Z) h.posR) 2
  rw [Masses.energyOf,kinetic_identity] at he
  unfold credit at hc
  have hw := mul_le_mul_of_nonneg_left (hc.trans
    (sub_le_sub hv (le_refl _))) (outer_pos M).le
  have hb := h.binding
  unfold budget
  simp only [div_eq_mul_inv] at hw hb he ⊢
  linarith only [hw,hb,he]

end Flyout

end ThreeBody.Space
