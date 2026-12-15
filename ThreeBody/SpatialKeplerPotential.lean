module

public import ThreeBody.SpatialKeplerSpeed
public import ThreeBody.SpaceNewtonTransportRemainder

/-! # The potential left after removing its constant and linear terms -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

open Newton.Transport

def defect (x y : E) : ℝ :=
  ‖x+y‖⁻¹ - ‖x‖⁻¹ + ⟪pull x,y⟫

def residual (x y : E) : E :=
  pull (x+y) - pull x - variation x y

lemma defect_formula (hx : 0 < ‖x‖) (hy : 0 < ‖x+y‖) :
    defect x y = (‖x+y‖-‖x‖)^2/(‖x‖^2*‖x+y‖) +
      ((‖x+y‖-‖x‖)^2-‖y‖^2)/(2*‖x‖^3) := by
  have he : ⟪x,y⟫ = (‖x+y‖^2-‖x‖^2-‖y‖^2)/2 := by
    rw [norm_add_sq_real]; ring
  rw [defect,pull,real_inner_smul_left,he]
  field_simp
  ring

lemma defect_bound (hd : 0 < d) (ha : d ≤ ‖x‖) (hb : d ≤ ‖x+y‖) :
    ‖defect x y‖ ≤ ‖y‖^2/d^3 := by
  have hA := hd.trans_le ha
  have hB := hd.trans_le hb
  have hq : (‖x+y‖-‖x‖)^2 ≤ ‖y‖^2 := by
    have h := abs_norm_sub_norm_le (x+y) x
    rw [add_sub_cancel_left] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₁ : (‖x+y‖-‖x‖)^2/(‖x‖^2*‖x+y‖) ≤ ‖y‖^2/d^3 := by
    apply (div_le_div_of_nonneg_right hq (by positivity)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ hd.le ha 2) hb hd.le (sq_nonneg _)
  have h₂ : ‖y‖^2/(2*‖x‖^3) ≤ ‖y‖^2/d^3 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith only [pow_le_pow_left₀ hd.le ha 3,pow_pos hA 3]
  rw [Real.norm_eq_abs,defect_formula hA hB,sub_div]
  have h₃ := div_le_div_of_nonneg_right hq (show (0:ℝ) ≤ 2*‖x‖^3 by positivity)
  have h₄ : 0 ≤ (‖x+y‖-‖x‖)^2/(‖x‖^2*‖x+y‖) := by positivity
  have h₅ : 0 ≤ (‖x+y‖-‖x‖)^2/(2*‖x‖^3) := by positivity
  exact abs_le.mpr ⟨by linarith only [h₂,h₄,h₅], by linarith only [h₁,h₃]⟩

end Tidal.Scattering

end ThreeBody.Space
