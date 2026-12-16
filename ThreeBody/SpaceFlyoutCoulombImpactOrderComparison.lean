module

public import ThreeBody.SpaceFlyoutCoulombImpactDuoSixteen
public import ThreeBody.SpaceFlyoutCoulombImpactSharpOrders

/-! # The finite reading test applied to two realized impacts -/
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
namespace Fork
open Multipole
variable {x' y' d' : E} {P' : Triple3} {z₁ : Imprint}

def rotatedSkew (M : Masses) (x y d : E) :=
  binding M^3*(A3 M*oddSlope x y d/‖x‖^7)

/-- Test on realized algebraic snapshots. The two triples need not have
the same masses. All geometric quantities here are evaluated at the
contact itself. -/
theorem compare_sixteen
    (j : Actual M e t x y d Q V D f) (k : Actual N e t x' y' d' Q' V' D' f')
    (hm : Inertia.marker M=Inertia.marker N)
    (hs : seven M e x y d=seven N e x' y' d')
    (ht : eighth M e x y d=eighth N e x' y' d')
    (hu : ninth M x y d=ninth N x' y' d') :
    Jet 16 (inertiaAt M f) t (inertiaAt N f') t ↔
      quartic M x d=quartic N x' d' ∧ rotatedSkew M x y d=rotatedSkew N x' y' d' ∧
      degree16 M x y d=degree16 N x' y' d' := by
  have hh := k.measures
  rw [←hs,←ht,←hu] at hh
  have h : Nine (inertiaAt M f) t (inertiaAt N f') t := ⟨_,_,_,j.measures,hh⟩
  rw [through_sixteen j.regular k.regular j.sight k.sight hm,and_iff_right h,
    skewChange,skewChange,directionalSkew,directionalSkew,reach,reach,swell,swell,
    j.place,j.rate,k.place,k.rate]
  rfl

end Fork

end Impact

end Tidal.LongRange

end ThreeBody.Space
