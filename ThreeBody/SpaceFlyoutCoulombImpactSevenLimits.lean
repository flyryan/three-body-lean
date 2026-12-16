module

public import ThreeBody.SpaceFlyoutCoulombImpactReadHalf
public import ThreeBody.SpaceFlyoutCoulombImpactSixLimits

/-! # Seven scalar limits of the inertia acceleration at one binary contact -/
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

theorem Sight.seven_limits (j : Sight M e D f τ d) :
    Seventh τ (signature M) (finite M e f τ) (measuredSquare (internal M e f τ))
      (rateOf (inertiaAt M f) τ (Impact.exterior M (f τ)))
      (tidalCoeff (signature M) (internal M e f τ) (tide M (jacobi M f τ) d))
      (imprintSkew M e f τ d)
      (45/7*signature M*tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d)
      (sensor (inertiaAt M f)) := by
  refine ⟨j.six,?_⟩
  have hv := j.arc.read_rate (binding_pos M) j.virial_jet j.exterior_jet j.measured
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
  rw [hb,hc,hh,excess_eq hp (binding_pos M),Channel.mass_identity] at hv
  exact hv

end Impact

end Tidal.LongRange

end ThreeBody.Space
