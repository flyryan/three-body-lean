module

public import ThreeBody.SpaceFlyoutCoulombImpactHarmonics

/-! # Finite Legendre identities with exact remainders -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace Multipole

def scaleSq (z S u : ℝ) := 1-2*z*u+S*u^2

def series (z S u : ℝ) :=
  1+z*u+L2 z S*u^2+L3 z S*u^3+L4 z S*u^4+L5 z S*u^5

def response (z S u : ℝ) :=
  z*u+2*L2 z S*u^2+3*L3 z S*u^3+4*L4 z S*u^4+5*L5 z S*u^5

def power (z S u n h : ℝ) :=
  -h+(S*n-3*z*h)*u+V2 z S n h*u^2+V3 z S n h*u^3

def sqDefect (z S u : ℝ) :=
  let b4 := 2*L4 z S+2*z*L3 z S+(L2 z S)^2
  let b5 := 2*L5 z S+2*z*L4 z S+2*L2 z S*L3 z S
  let b6 := 2*z*L5 z S+2*L2 z S*L4 z S+(L3 z S)^2
  let b7 := 2*L2 z S*L5 z S+2*L3 z S*L4 z S
  let b8 := 2*L3 z S*L5 z S+(L4 z S)^2
  let b9 := 2*L4 z S*L5 z S
  let b10 := (L5 z S)^2
  (b6-2*z*b5+S*b4)+(b7-2*z*b6+S*b5)*u+(b8-2*z*b7+S*b6)*u^2+
  (b9-2*z*b8+S*b7)*u^3+(b10-2*z*b9+S*b8)*u^4+(S*b9-2*z*b10)*u^5+S*b10*u^6

def shiftDefect (z S u : ℝ) :=
  11*z*L5 z S-5*S*L4 z S-6*S*L5 z S*u

def powerDefect (z S u n h : ℝ) :=
  (S*n*L3 z S-h*L4 z S+2*z*V3 z S n h-S*V2 z S n h)+
    (S*n*L4 z S-h*L5 z S-S*V3 z S n h)*u+S*n*L5 z S*u^2

set_option maxHeartbeats 2000000 in
lemma legendre (z S u : ℝ) :
    scaleSq z S u*(series z S u)^2-1=u^6*sqDefect z S u := by
  unfold scaleSq series sqDefect L2 L3 L4 L5
  ring

lemma legendre_radial (z S u : ℝ) :
    (z*u-S*u^2)*series z S u-scaleSq z S u*response z S u =
      u^6*shiftDefect z S u := by
  unfold scaleSq series response shiftDefect L2 L3 L4 L5
  ring

lemma legendre_power (z S u n h : ℝ) :
    (S*u*n-h)*series z S u-scaleSq z S u*power z S u n h =
      u^4*powerDefect z S u n h := by
  unfold scaleSq series power powerDefect V2 V3 L2 L3 L4 L5
  ring

end Multipole

end Impact

end Tidal.LongRange

end ThreeBody.Space
