module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoRadii

/-! # Dynamical response of the two normalized binary separations -/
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

lemma Site.weighted_radius (j : Site M e D f τ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun s => innerMass M*lengthAt f s^2)
      (2*innerFlow M f t) t := by
  filter_upwards [j.arc.square_rate] with t ht
  convert! ht.const_mul (innerMass M) using 1
  rw [innerFlow]
  ring

namespace Duo
variable (l : Duo M N e D f d D' f' w τ α)
include l

/-- A balance between direct forcing and the singular change of the radius.
The observer sees their sum. -/
theorem balance {m : ℕ}
    (hr : Diff τ (m+3) (sensor (inertiaAt M f)) (sensor (inertiaAt N f')) r)
    (hw : Diff τ (m+3) (fieldPart M f) (fieldPart N f') a)
    (hb : Diff τ (m+3) (tidePart M f) (tidePart N f') b)
    (hc : Diff τ m (applied M f) (applied N f') c) :
    9*(a-r)=3*(2*(3*(r+a+b-2*(3*c/(m+3)))/(m+6)))/(m+9) := by
  have hk := hc.integral l.j.kinetic_diff l.k.kinetic_diff
    (l.first_kinetic.lower (by decide : 0<3))
  have hi := ((((hr.plus hw).plus hb).minus (hk.scale 2)).integral
    l.j.core_diff l.k.core_diff l.inner_start).scale 2
  have hz : Diff τ 0 (fun t => innerMass M*lengthAt f t^2)
      (fun t => innerMass N*lengthAt f' t^2) 0 := by
    simpa using toDiff0 ((l.j.length_zero.pow 2).const_mul (innerMass M))
      ((l.k.length_zero.pow 2).const_mul (innerMass N))
  have he := hi.integral l.j.weighted_radius l.k.weighted_radius hz
  push_cast at he
  rw [show (m:ℝ)+3+3+3=m+9 by ring,show (m:ℝ)+3+3=m+6 by ring] at he
  exact (l.squared hw hr).uniq he

end Duo

end Impact

end Tidal.LongRange

end ThreeBody.Space
