module

public import ThreeBody.SpaceFlyoutCoulombImpactHighWork

/-! # The fifth limit of the physical inertia sensor measures a directional tide -/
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
def tidalCoeff (η h γ : ℝ) := 6*η*γ-4*h^3/75

namespace Sight
variable (j : Sight M e D f τ d)
include j


lemma exterior_high :
    Tendsto (fun t => (exteriorDatum M e f t-exteriorDatum M e f τ -
       rateOf (inertiaAt M f) τ (Impact.exterior M (f τ))*(t-τ))/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 (binding M*tide M (jacobi M f τ) d/(2*gm M))) := by
  have hv := (j.work.const_mul (innerMass M)).add (j.outer_remainder.const_mul (outerMass M))
  rw [mul_zero,add_zero,←Channel.mass_identity,show
    binding M/gm M*(tide M (jacobi M f τ) d/2)=binding M*tide M (jacobi M f τ) d/(2*gm M)
      by ring,Channel.mass_identity] at hv
  apply hv.congr'
  filter_upwards with t
  rw [rateOf,←dilationAt,←j.field_power,exteriorDatum,exteriorDatum]
  have hz := Site.inner_energy M e f t
  have hc := Site.inner_energy M e f τ
  rw [show Impact.exterior M (f t) =
    innerMass M * instant M e f t - e + outerMass M * ‖deriv (jacobi M f) t‖^2/2 by
      linarith only [hz],
    show Impact.exterior M (f τ) =
    innerMass M * instant M e f τ - e + outerMass M * ‖deriv (jacobi M f) τ‖^2/2 by
      linarith only [hc]]
  ring

/-- No clock other than physical time and no coordinate except inertia is
used on the measurement side of this statement. -/
theorem refined :
    Refined τ (signature M) (finite M e f τ) (measuredSquare (internal M e f τ))
      (rateOf (inertiaAt M f) τ (Impact.exterior M (f τ)))
      (tidalCoeff (signature M) (internal M e f τ) (tide M (jacobi M f τ) d))
      (sensor (inertiaAt M f)) := by
  have hv := j.arc.refined (binding_pos M) j.quadratic j.exterior_high j.measured
  have hp := gm_pos M
  have hb : binding M * (2*instant M e f τ)/(10*gm M) = internal M e f τ/5 := by
    rw [internal,←Channel.mass_identity M]
    field_simp
    ring
  have hc : 30/7*(2*instant M e f τ/(10*gm M))^2*binding M^2 =
      measuredSquare (internal M e f τ) := by
    rw [internal,←Channel.mass_identity M,measuredSquare]
    field_simp
    ring
  have hh : (4*tide M (jacobi M f τ) d/(3*gm M)-20/3*(2*instant M e f τ/(10*gm M))^3)*
      binding M^3 = tidalCoeff (signature M) (internal M e f τ) (tide M (jacobi M f τ) d) := by
    rw [internal,←Channel.mass_identity M,tidalCoeff,signature,firstCoeff]
    field_simp
    ring
  rw [hb,hc,hh] at hv
  exact hv

end Sight

end Impact

end Tidal.LongRange

end ThreeBody.Space
