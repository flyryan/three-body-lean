module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeOpposite
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeComparable

/-! # Eight rejected changes to the degree 25 certificates -/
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
namespace Free

namespace Controls

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

/-- Change only the common second force parameter, by 2^(-84). -/
def moved (p : Plan 12) : Plan 12 :=
  {p with c := fun i => if i=11 then p.c i+2^236 else p.c i}

/-- Reverse the column testing degree 22. The absolute entry sizes and
the entire residual test at the center are unchanged. -/
def wrongWay (p : Plan 12) : Plan 12 :=
  {p with B := fun i k => if k=10 then -p.B i k else p.B i k}

lemma fits_reversal (p : Plan 12) (h : p.Fits) : (wrongWay p).Fits := by
  refine ⟨h.1,fun i k => ?_⟩
  simpa [wrongWay,apply_ite abs] using h.2 i k

lemma center_reversal (p : Plan 12) (h : CenterOK p equations) :
    CenterOK (wrongWay p) equations := h

/-- Neither proof is allowed to replace a radius by a single binary unit. -/
theorem width_opposite : ¬({Opposite.plan with b := 1} : Plan 12).Fits := by decide +kernel
theorem width_comparable : ¬({Comparable.plan with b := 1} : Plan 12).Fits := by decide +kernel

theorem moved_opposite : ¬CenterOK (moved Opposite.plan) equations := by decide +kernel
theorem moved_comparable : ¬CenterOK (moved Comparable.plan) equations := by decide +kernel

theorem reverse_opposite : ¬ColumnOK (wrongWay Opposite.plan) equations 10 := by decide +kernel
theorem reverse_comparable : ¬ColumnOK (wrongWay Comparable.plan) equations 10 := by decide +kernel

/-- An adjacent interval for the order-26 discrepancy fails, even with
all the same coordinates and a valid contraction certificate. -/
theorem discrepancy_opposite :
    ¬reaches (10^15) (lastFloor true+1) (terminal Opposite.plan.region) := by decide +kernel

theorem discrepancy_comparable :
    ¬reaches (10^15) (lastFloor false+1) (terminal Comparable.plan.region) := by decide +kernel

end Controls

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
