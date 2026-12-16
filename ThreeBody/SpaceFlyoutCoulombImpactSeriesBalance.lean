module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesModes

/-! # Mass and length scalings in the physical signal -/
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
namespace ContactSeries
/-- The physical units cancel between the two squared-length rows.
Both multipliers in this identity are positive at a genuine binary. -/
def Balanced (m : Constants) (I Λ : ℝ) := I*m.g*m.mix=Λ*m.pressure

lemma pressure_eq (M : Masses) {R : ℝ} (hl : 0<ℓ) (hR : 0<R) :
    (constants M ℓ R).pressure=M.G*M.m₁/R^3 := by
  simp only [Constants.pressure,constants]
  field_simp

lemma actual_balance (M : Masses) {R : ℝ} (hl : 0<ℓ) (hR : 0<R) :
    Balanced (constants M ℓ R) (outerMass M*R^2) (innerMass M*ℓ^2) := by
  rw [Balanced,pressure_eq M hl hR]
  simp only [Constants.mix,constants,left,right,outerMass,innerMass]
  have := M.total_pos
  have := add_pos M.h₂ M.h₃
  field_simp

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

theorem reduced : Reduced (constants M ℓ R)
    (initial ℓ R (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d)
    (rows (constants M ℓ R) X Y) :=
  ⟨l.coefficients,Flyout.split M,div_ne_zero l.positive.ne' l.distant.ne'⟩

lemma balance : Balanced (constants M ℓ R) (outerMass M*R^2) (innerMass M*ℓ^2) :=
  actual_balance M l.positive l.distant

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
