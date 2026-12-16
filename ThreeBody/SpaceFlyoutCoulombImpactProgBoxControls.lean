module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxPositive
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxNegative

/-! # Eight rejected changes to the degree 23 certificates -/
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
namespace Controls

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

/-- Change only the common cusp coefficient, by 2^(-84). -/
def moved (p : Plan 11) : Plan 11 :=
  {p with c := fun i => if i=10 then p.c i+2^236 else p.c i}

/-- Reverse the column testing degree 18. The absolute entry sizes and
the entire residual test at the center are unchanged. -/
def wrongWay (p : Plan 11) : Plan 11 :=
  {p with B := fun i k => if k=8 then -p.B i k else p.B i k}

lemma fits_reversal (p : Plan 11) (h : p.Fits) : (wrongWay p).Fits := by
  refine ⟨h.1,fun i k => ?_⟩
  simpa [wrongWay,apply_ite abs] using h.2 i k

lemma center_reversal (p : Plan 11) (h : CenterOK p equations) :
    CenterOK (wrongWay p) equations := h

/-- Neither proof is allowed to replace a radius by a single binary unit. -/
theorem width_positive : ¬({Positive.plan with b := 1} : Plan 11).Fits := by decide +kernel
theorem width_negative : ¬({Negative.plan with b := 1} : Plan 11).Fits := by decide +kernel

theorem moved_positive : ¬CenterOK (moved Positive.plan) equations := by decide +kernel
theorem moved_negative : ¬CenterOK (moved Negative.plan) equations := by decide +kernel

theorem reverse_positive : ¬ColumnOK (wrongWay Positive.plan) equations 8 := by decide +kernel
theorem reverse_negative : ¬ColumnOK (wrongWay Negative.plan) equations 8 := by decide +kernel

/-- An adjacent interval for the order-24 discrepancy fails, even with
all the same coordinates and a valid contraction certificate. -/
theorem discrepancy_positive :
    ¬reaches (10^15) (lastFloor true+1) (terminal Positive.plan.region) := by decide +kernel

theorem discrepancy_negative :
    ¬reaches (10^15) (lastFloor false+1) (terminal Negative.plan.region) := by decide +kernel

end Controls

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
