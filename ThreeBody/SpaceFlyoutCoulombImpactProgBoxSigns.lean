module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxDigits

/-! # Physical signs, balances and two distinct normalized mass ranges -/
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
variable {side : Bool} {x : Point 11}

namespace Root

/-- Strict inequalities needed for a physical realization, with
disjoint normalized mass ranges for the two outside bodies. -/
structure Signs (side : Bool) (x : Point 11) : Prop where
  single : 0 < x 0
  first_low : x 0 + 2/9 < 1000*x 0
  first_high : 2*x 0 < x 0 + 2/9
  second_low : 999*(x 0 + 2/9) < 1000*x 1
  second_high : x 1 < x 0 + 2/9
  contrast : if side then 0 < x 4 ∧ 0 < x 5 else x 4 < 0 ∧ x 5 < 0
  angle : 0 < x 6 ∧ x 6 < 1/2
  angle' : 1/2 < x 7 ∧ x 7 < 1
  speed : 0 < x 8 ∧ x 8 < 1/5
  shift : x 9 < 0
  cusp : 0 < x 10

theorem signs (j : Root side x) : Signs side x := by
  have h0 := j.coordinates 0
  have h1 := j.coordinates 1
  have h4 := j.coordinates 4
  have h5 := j.coordinates 5
  have h6 := j.coordinates 6
  have h7 := j.coordinates 7
  have h8 := j.coordinates 8
  have h9 := j.coordinates 9
  have h10 := j.coordinates 10
  cases side <;>
    norm_num [reached,floors,Matrix.cons_val] at h0 h1 h4 h5 h6 h7 h8 h9 h10
  all_goals
    constructor
    · linarith only [h0]
    · linarith only [h0]
    · linarith only [h0]
    · linarith only [h0,h1]
    · linarith only [h0,h1]
    · norm_num; constructor <;> linarith only [h4,h5]
    · constructor <;> linarith only [h6]
    · constructor <;> linarith only [h7]
    · constructor <;> linarith only [h8]
    · linarith only [h9]
    · linarith only [h10]

lemma strict_gap (j : Root side x) :
    if side then terminal x < -(2/10^9) else 1/10^9 < terminal x := by
  have h := j.separation
  cases side <;> norm_num [lastFloor,reached] at h ⊢ <;> linarith

lemma balances (j : Root side x) :
    (x 0+2/9)*x 2=x 10*x 0 ∧ (x 0+2/9)*x 3=x 10*x 1 ∧
    x 4^2+4*x 2=1 ∧ 4*(x 5^2+4*x 3)^3=81*(x 0+2/9-x 1)^2 := by
  have g0 := j.exact_eq 0
  have g1 := j.exact_eq 1
  have g2 := j.exact_eq 2
  have g3 := j.exact_eq 3
  norm_num [system,Engine.num,Engine.add,Engine.sub,Engine.byNat,Engine.mul,
    gravity,factor] at g0 g1 g2 g3
  exact ⟨by linarith only [g0],by linarith only [g1],by linarith only [g2],
    by linarith only [g3]⟩

end Root

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
