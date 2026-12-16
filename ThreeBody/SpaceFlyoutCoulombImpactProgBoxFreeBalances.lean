module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeDigits

/-! # Physical signs, common cusp and different conserved quantities -/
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

variable {side : Bool} {x : Point 12}

noncomputable def gA (x : Point 12) := x 0 + 2/9
noncomputable def vB (x : Point 12) := x 8 - gA x + x 11 + 2*x 10*x 9
noncomputable def energyA (x : Point 12) := 5*x 10*x 9/9+x 8/2-gA x
noncomputable def energyB (x : Point 12) := 5*x 10*(-x 9)/9+vB x/2-x 11

namespace Root

/-- The two systems have different force parameters and different
squared speeds. The second datum has positive energy in the first
example and negative energy in the comparable-mass example. -/
structure Signs (side : Bool) (x : Point 12) : Prop where
  single : 0 < x 0
  outside : 0 < x 1
  apart : x 1 < x 11
  cosine : -1 < x 6 ∧ x 6 < 1
  cosine' : 0 < x 7 ∧ x 7 < 1
  speed : 0 < vB x
  slower : vB x < x 8
  cusp : 0 < x 10
  energy : energyA x < 0
  totals : energyA x < energyB x
  split : if side then 0 < energyB x else energyB x < 0

theorem signs (j : Root side x) : Signs side x := by
  have h0 := j.coordinates 0
  have h1 := j.coordinates 1
  have h6 := j.coordinates 6
  have h7 := j.coordinates 7
  have h8 := j.coordinates 8
  have h9 := j.coordinates 9
  have h10 := j.coordinates 10
  have h11 := j.coordinates 11
  cases side <;>
    norm_num [reached,floors,Matrix.cons_val] at h0 h1 h6 h7 h8 h9 h10 h11
  · have hm : -(28/100:ℝ) < x 10*x 9 ∧ x 10*x 9 < -(27/100:ℝ) := by
      constructor
      · nlinarith only [h9,h10,mul_pos (show 0 < x 10 by linarith)
          (show 0<x 9+85/100 by linarith)]
      · nlinarith only [h9,h10,mul_neg_of_neg_of_pos (show x 9+84/100<0 by linarith)
          (show 0<x 10-323/1000 by linarith)]
    have hv : 0 < vB x := by
      unfold vB gA
      nlinarith only [h8,h0,h9,h10,h11,mul_pos (show 0 < x 10 by linarith)
        (show 0 < 849/1000 + x 9 by linarith)]
    constructor
    · linarith only [h0]
    · linarith only [h1]
    · linarith only [h1,h11]
    · constructor <;> linarith only [h6]
    · constructor <;> linarith only [h7]
    · exact hv
    · unfold vB gA; linarith only [hm,h0,h11]
    · linarith only [h10]
    · unfold energyA gA; linarith only [h8,h0,hm]
    · unfold energyA energyB vB gA; linarith only [h8,h0,h11,hm]
    · norm_num [energyB,vB,gA]; linarith only [h8,h0,h11,hm]
  have hm : (11/1000:ℝ) < x 10*x 9 ∧ x 10*x 9 < 12/1000 := by
    constructor
    · nlinarith only [h9,h10,mul_pos (show 0<x 9-129/1000 by linarith)
        (show 0<x 10-875/10000 by linarith)]
    · nlinarith only [h9,h10,mul_neg_of_neg_of_pos (show x 10-88/1000<0 by linarith)
        (show 0<x 9 by linarith)]
  constructor
  · linarith only [h0]
  · linarith only [h1]
  · linarith only [h1,h11]
  · constructor <;> linarith only [h6]
  · constructor <;> linarith only [h7]
  · unfold vB gA; linarith only [h8,h0,h11,hm]
  · unfold vB gA; linarith only [hm,h0,h11]
  · linarith only [h10]
  · unfold energyA gA; linarith only [h8,h0,hm]
  · unfold energyA energyB vB gA; linarith only [h8,h0,h11,hm]
  · norm_num [energyB,vB,gA]; linarith only [h8,h0,h11,hm]

lemma strict_gap (j : Root side x) : terminal x ≠ 0 := by
  have h := j.separation
  cases side <;> norm_num [lastFloor,reached] at h <;> intro he <;> linarith

lemma balances (j : Root side x) :
    (x 0+2/9)*x 2=x 10*x 0 ∧ x 11*x 3=x 10*x 1 ∧
    x 4^2+4*x 2=1 ∧ 4*(x 5^2+4*x 3)^3=81*(x 11-x 1)^2 := by
  have g0 := j.exact_eq 0
  have g1 := j.exact_eq 1
  have g2 := j.exact_eq 2
  have g3 := j.exact_eq 3
  norm_num [system,Engine.num,Engine.add,Engine.sub,Engine.byNat,Engine.mul,
    gravity,factor] at g0 g1 g2 g3
  exact ⟨by linarith only [g0],by linarith only [g1],by linarith only [g2],
    by linarith only [g3]⟩

end Root

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
