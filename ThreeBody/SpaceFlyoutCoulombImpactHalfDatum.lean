module

public import ThreeBody.SpaceFlyoutCoulombImpactExternalHalf

/-! # Joining the two energy expansions at a coalescence -/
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

theorem Sight.exterior_jet (j : Sight M e D f τ d) :
    Half τ (lengthAt f)
      (fun t => exteriorDatum M e f t-rateOf (inertiaAt M f) τ (Impact.exterior M (f τ))*(t-τ))
      (exteriorDatum M e f τ) 0 (binding M*tide M (jacobi M f τ) d/(2*gm M))
      (binding M/gm M*octupole M (jacobi M f τ) d+
        curvature M (jacobi M f τ) (deriv (jacobi M f) τ)/(9*gm M))
      (binding M/gm M*(tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d/2)) := by
  have hv := (j.energy_jet.top.const_mul (innerMass M)).add (j.outer_half.const_mul (outerMass M))
  have hp := outer_pos M
  rw [Channel.mass_identity]
  refine ⟨j.arc.scales,?_⟩
  convert! hv.congr' _ using 2
  · field_simp
    ring
  filter_upwards with t
  rw [rateOf,←dilationAt,←j.field_power,exteriorDatum,exteriorDatum,curvature]
  have hz := Site.inner_energy M e f t
  have hc := Site.inner_energy M e f τ
  rw [show Impact.exterior M (f t) =
    innerMass M * instant M e f t - e + outerMass M * ‖deriv (jacobi M f) t‖^2/2 by
      linarith only [hz],
    show Impact.exterior M (f τ) =
    innerMass M * instant M e f τ - e + outerMass M * ‖deriv (jacobi M f) τ‖^2/2 by
      linarith only [hc],←Channel.mass_identity M]
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
