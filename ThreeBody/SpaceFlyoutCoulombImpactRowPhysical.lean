module

public import ThreeBody.SpaceFlyoutCoulombImpactRowReadings

/-! # Physical binary observations without an energy or marker comparison -/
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
abbrev Physical (M : Masses) (e : ℝ) (f : ℝ → Triple3) (τ : ℝ)
    (d : E) (ℓ R : ℝ) :=
  Readout (term (chart (inertiaAt M f) τ)) (outerMass M*R^2) (innerMass M*ℓ^2)
    (⟪jacobi M f τ,d⟫/R) (⟪jacobi M f τ,deriv (jacobi M f) τ⟫/R^2)
    (⟪deriv (jacobi M f) τ,d⟫/R) (‖deriv (jacobi M f) τ‖^2/R^2)
    (9*instant M e f τ/(5*ℓ^2)) (M.G*M.total/R^3) (M.G*M.m₁/R^3)
    ((left M-right M)*(ℓ/R)) (left M*right M*(ℓ/R)^2)

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

theorem readout : Physical M e f τ d ℓ R := by
  have k := l.reduced.readings l.balance
  rw [pressure_eq M l.positive l.distant] at k
  simp only [initial,Constants.shift,Constants.mix,constants] at k
  rw [show 3*⟪jacobi M f τ,deriv (jacobi M f) τ⟫/R^2/3=
      ⟪jacobi M f τ,deriv (jacobi M f) τ⟫/R^2 by ring,
    show 3*⟪deriv (jacobi M f) τ,d⟫/R/3=⟪deriv (jacobi M f) τ,d⟫/R by ring,
    show 9*‖deriv (jacobi M f) τ‖^2/R^2/9=‖deriv (jacobi M f) τ‖^2/R^2 by ring] at k
  unfold Physical
  rw [l.expansion]
  exact k

end Frame

/-- The first fourteen physical orders hold at any binary reached
from ordinary data. There is no energy, sign, or orientation restriction. -/
theorem physical (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) :
    Physical M e f τ d ℓ ‖jacobi M f τ‖ := by
  obtain ⟨_,_,l⟩ := normalized j hl H ho
  exact l.readout

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
