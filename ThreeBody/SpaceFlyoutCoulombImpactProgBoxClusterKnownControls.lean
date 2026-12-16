module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterKnownProof

/-! # Integer checks for changes to the same-mass proposal -/
@[expose] public section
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Known

namespace Controls

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

/-- Reverse only the high-order column. -/
def reversed : Plan 6 := {plan with B := fun i k => if k=5 then -(plan.B i k) else plan.B i k}

/-- Move the first contact cosine by 2^(-90). -/
def moved : Plan 6 := {plan with c := fun i => if i=2 then plan.c i+2^230 else plan.c i}

theorem reverse_fits : reversed.Fits := by decide +kernel
theorem reverse_center : CenterOK reversed equations := by decide +kernel
theorem reverse_column : ¬ColumnOK reversed equations 5 := by decide +kernel
theorem moved_center : ¬CenterOK moved equations := by decide +kernel
theorem reduce_radius : ¬({plan with b := 1} : Plan 6).Fits := by decide +kernel
theorem changed_separation :
    ¬reaches (10^15) (lastFloor+1) (terminal plan.region) := by decide +kernel

end Controls

end Known

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
