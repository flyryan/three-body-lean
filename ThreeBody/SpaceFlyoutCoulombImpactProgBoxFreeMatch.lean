module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxDigits

/-! # Comparing collision coefficients without specifying the integrals -/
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

/-- A stationary contact pair. Both have normalized inertia one, the
same cusp coefficient and opposite shifts in the inner energy.
The change in squared outer speed matches the sixth term. The first
contact is normalized to have (w² + 4r) = 1. -/
def gravity {S : Type} [Engine S] (x : Fin 12 → S) : S := x 0 +ₚ (num 2 /ₚ 9)

def firstInput {S : Type} [Engine S] (x : Fin 12 → S) : Input S :=
  ⟨num 1, x 10, x 6, num 0, num 0, x 8, x 9, gravity x, x 0, x 4, x 2⟩

def adjusted {S : Type} [Engine S] (x : Fin 12 → S) :=
  x 8 -ₚ gravity x +ₚ x 11 +ₚ num 2 *ₚ x 10 *ₚ x 9

def secondInput {S : Type} [Engine S] (x : Fin 12 → S) : Input S :=
  ⟨num 1, x 10, x 7, num 0, num 0, adjusted x, num 0 -ₚ x 9, x 11, x 1, x 5, x 3⟩

def factor {S : Type} [Engine S] (x : Fin 12 → S) : S := x 5 *ₚ x 5 +ₚ num 4 *ₚ x 3

/-- Four physical equations and equality of the eight even coefficients
of orders ten through twenty-four. -/
def system {S : Type} [Engine S] (x : Fin 12 → S) (i : Fin 12) : S :=
  if i=0 then gravity x *ₚ x 2 -ₚ x 10 *ₚ x 0
  else if i=1 then x 11 *ₚ x 3 -ₚ x 10 *ₚ x 1
  else if i=2 then x 4 *ₚ x 4 +ₚ num 4 *ₚ x 2 -ₚ num 1
  else if i=3 then num 4 *ₚ factor x *ₚ factor x *ₚ factor x -ₚ
    num 81 *ₚ (x 11 -ₚ x 1) *ₚ (x 11 -ₚ x 1)
  else
    let n := 10+2*(i.val-4)
    halfBatch (firstInput x) 24 n -ₚ halfBatch (secondInput x) 24 n

section
variable {S T₀ : Type} [Engine S] [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {x : Fin 12 → S} {y : Fin 12 → T₀} (hx : ∀ i, R (x i) (y i))

include sim hx

theorem gravity_sound : R (gravity x) (gravity y) :=
  sim.plus (hx 0) (sim.by_nat 9 (sim.nat 2))

theorem first_read : Reads R (firstInput x) (firstInput y) :=
  ⟨sim.nat 1,hx 10,hx 6,sim.nat 0,sim.nat 0,hx 8,hx 9,gravity_sound sim hx,hx 0,hx 4,hx 2⟩

theorem adjusted_sound : R (adjusted x) (adjusted y) :=
  sim.plus (sim.plus (sim.minus (hx 8) (gravity_sound sim hx)) (hx 11))
    (sim.times (sim.times (sim.nat 2) (hx 10)) (hx 9))

theorem second_read : Reads R (secondInput x) (secondInput y) :=
  ⟨sim.nat 1,hx 10,hx 7,sim.nat 0,sim.nat 0,adjusted_sound sim hx,
    sim.minus (sim.nat 0) (hx 9),hx 11,hx 1,hx 5,hx 3⟩

theorem system_sound (i : Fin 12) : R (system x i) (system y i) := by
  have g₀ := gravity_sound sim hx
  unfold system
  split
  · exact sim.minus (sim.times g₀ (hx 2)) (sim.times (hx 10) (hx 0))
  split
  · exact sim.minus (sim.times (hx 11) (hx 3)) (sim.times (hx 10) (hx 1))
  split
  · exact sim.minus (sim.plus (sim.times (hx 4) (hx 4))
      (sim.times (sim.nat 4) (hx 2))) (sim.nat 1)
  split
  · have f₀ : R (factor x) (factor y) :=
      sim.plus (sim.times (hx 5) (hx 5)) (sim.times (sim.nat 4) (hx 3))
    have e₀ := sim.minus (hx 11) (hx 1)
    exact sim.minus (sim.times (sim.times (sim.times (sim.nat 4) f₀) f₀) f₀)
      (sim.times (sim.times (sim.nat 81) e₀) e₀)
  have hn : 10+2*(i.val-4)≤24 := by omega
  exact sim.minus (sim.halfAgree (first_read sim hx) hn)
    (sim.halfAgree (second_read sim hx) hn)

end

def equations : Circuit 12 12 where
  run := system
  sound sim _ _ hx := system_sound sim hx

end Free

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
