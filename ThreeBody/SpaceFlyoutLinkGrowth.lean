module

public import ThreeBody.SpaceFlyoutLinkCancel

/-! # Uniform growth estimate after cancellation of the Kepler terms -/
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

open Newton.Ribbon.Sec (Bound)

namespace Near
variable (H : Near b δ z₁ z₂)
include H

lemma tiny : (1/b^3) * scale b δ ≤ δ/5000000 := by
  have hp := H.high
  have hd := H.pos
  unfold scale
  field_simp
  nlinarith only [H.floor]

set_option maxHeartbeats 650000 in
theorem flux_le : flux z₁ z₂ ≤ scale b δ * δ / 4 := by
  have hp := H.high
  have hd := H.pos
  have hx := H.amplitude
  have he : |z₁.h| ≤ 21/10 := abs_le.mpr
    ⟨H.first.energy.1,by linarith only [H.first.energy.2]⟩
  apply (flux_bound z₁ z₂).trans
  apply le_trans (b:=
    2 * (27/10*scale b δ) * (2*(9/500*δ)*(11/10) + 70/b^3*scale b δ)
    + 2*(3/b^3) * (7/5*scale b δ)^2
    + 4*(21/10) * ((7/5*scale b δ) * (30/b^3*scale b δ))
    + 72 * (9/20*scale b δ) * (70/b^3*scale b δ))
  · have ho := H.position_rate
    have ht := H.temperature
    have hw := H.second.moderate
    have hk := H.drift_core
    have hh := H.small_h
    have hf := H.impulse.rise
    have hc := H.drift_w
    have hu := H.eccentricity
    have ha := H.drift_a
    gcongr
  have hc := mul_le_mul_of_nonneg_right H.tiny hx.le
  simp only [div_eq_mul_inv] at hc ⊢
  linarith only [hc, mul_pos hx hd]

end Near

end Slow

end Shooting
end Tidal

end ThreeBody.Space
