module

public import ThreeBody.SpaceFlyoutCoulombImpactSightline

/-! # An exact second divided difference of the inverse-cube pull -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
def tilt (a b s u : ℝ) := (2*s+u)/(a+b)
def curlQ (a b s u : ℝ) :=
  tilt a b s u^2*((3*a^2+2*a*b+b^2)/(b^4*a^3)) -
    3*(1-tilt a b s u^2)/(2*b^5)
def curlF (a b s u : ℝ) := -tilt a b s u*((a^2+a*b+b^2)/(a^3*b^3))

lemma tilt_exact (ha : 0 < a) (hb : 0 < b)
    (hs : a^2=b^2+2*s*u+u^2) : a-b = u*tilt a b s u := by
  rw [tilt,←mul_div_assoc,eq_div_iff (by positivity)]
  linarith only [hs]

lemma curl_linear (ha : 0 < a) (hb : 0 < b)
    (hs : a^2=b^2+2*s*u+u^2) : (a^3)⁻¹=(b^3)⁻¹+u*curlF a b s u := by
  have h := tilt_exact ha hb hs
  rw [curlF,←mul_assoc,mul_neg,←h]
  field_simp
  ring

lemma curl_square (ha : 0 < a) (hb : 0 < b)
    (hs : a^2=b^2+2*s*u+u^2) : (a^3)⁻¹=(b^3)⁻¹-u*(3*s/b^5)+u^2*curlQ a b s u := by
  have h := tilt_exact ha hb hs
  have h₀ : (a^3)⁻¹=(b^3)⁻¹-3*(a-b)/b^4+
      (a-b)^2*((3*a^2+2*a*b+b^2)/(b^4*a^3)) := by field_simp;ring
  have h₁ : u^2*tilt a b s u^2=(a-b)^2 := by rw [←mul_pow,←h]
  rw [h₀,curlQ,mul_sub (u^2),←mul_assoc,h₁]
  rw [←mul_div_assoc (u^2),show u^2*(3*(1-tilt a b s u^2))=3*(u^2-(a-b)^2) by rw [←h₁];ring]
  have h₂ : 3*(u^2-(a-b)^2)=6*b*(a-b)-6*u*s := by linarith only [hs]
  rw [h₂]
  field_simp
  ring

def bend (x d : E) (u : ℝ) :=
  curlQ ‖x+u • d‖ ‖x‖ ⟪x,d⟫ u • x + curlF ‖x+u • d‖ ‖x‖ ⟪x,d⟫ u • d

end Impact

end Tidal.LongRange

end ThreeBody.Space
