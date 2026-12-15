module

public import ThreeBody.SpaceFlyoutLinkBounds

/-! # Cancellation in the differentiated oscillator energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Slow

open RadialPhase (instant outside)
open Tilt (mass base normal axis initial)
variable {p q : ℝ} {f' : ℝ → Triple3} {D' : Set ℝ} {α' : ℝ → ℝ}

variable {z₁ z₂ : Point} {z₃ z₄ : ℝ → Point} {δ X : ℝ}

def flux (z₁ z₂ : Point) :=
  2 * ⟪z₁.o-z₂.o, (2*(z₁.h-z₂.h)) • z₂.w + (z₁.dO-z₂.dO)⟫
    - 2*z₁.dh * ‖z₁.w-z₂.w‖^2
    - 4*z₁.h * ⟪z₁.w-z₂.w,z₁.dw-z₂.dw⟫
    + 72 * ⟪z₁.a-z₂.a,z₁.da-z₂.da⟫

lemma derivative (h : System z₃ t) (k : System z₄ t) :
    HasDerivAt (fun s => metric (z₃ s) (z₄ s)) (flux (z₃ t) (z₄ t)) t := by
  have hu := (h.oscillator.sub k.oscillator).norm_sq
  have hv := (h.impulse.sub k.impulse).norm_sq
  have ha := (h.vector.sub k.vector).norm_sq
  convert! (hu.sub ((h.energy.const_mul 2).mul hv)).add (ha.const_mul 36) using 1
  dsimp only [Pi.sub_apply,flux]
  rw [show (2*(z₃ t).h) • (z₃ t).w + (z₃ t).dO -
      ((2*(z₄ t).h) • (z₄ t).w + (z₄ t).dO) =
      (2*(z₃ t).h) • ((z₃ t).w-(z₄ t).w) +
      ((2*((z₃ t).h-(z₄ t).h)) • (z₄ t).w + ((z₃ t).dO-(z₄ t).dO)) by module,
    add_sub_add_comm (z₃ t).o]
  simp only [inner_add_right,real_inner_smul_right,
    real_inner_comm ((z₃ t).o-(z₄ t).o) ((z₃ t).w-(z₄ t).w)]
  ring

lemma flux_bound (z₁ z₂ : Point) :
    flux z₁ z₂ ≤
    2 * ‖z₁.o-z₂.o‖ * (2*|z₁.h-z₂.h| * ‖z₂.w‖ + ‖z₁.dO-z₂.dO‖)
    + 2*|z₁.dh| * ‖z₁.w-z₂.w‖^2
    + 4*|z₁.h| * (‖z₁.w-z₂.w‖ * ‖z₁.dw-z₂.dw‖)
    + 72 * ‖z₁.a-z₂.a‖ * ‖z₁.da-z₂.da‖ := by
  unfold flux
  rw [sub_eq_add_neg,sub_eq_add_neg _ (2*z₁.dh * _)]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (real_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_add_le _ _).trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ)<2)])
  · rw [←neg_mul,←mul_neg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)) (sq_nonneg _)
  · apply (neg_le_abs _).trans
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)

end Slow

end Shooting
end Tidal

end ThreeBody.Space
