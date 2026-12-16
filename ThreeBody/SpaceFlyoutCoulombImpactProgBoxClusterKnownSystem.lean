module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterEvent

/-! # A six-variable problem with one shared mass triple -/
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

/- The ratio of the inner masses is 41 to 59. Normalize ℓ=R.
Thus w=-9/50, r=2419/10000 and g-h=2/9. Only the two contact cosines,
the two angular momenta and the inner energy change between the records.
The two data sets have the same masses, distances at impact and gravity. -/

def lead {S : Type} [Engine S] (x : Fin 6 → S) : Input S :=
  node (x 0) (num 2419 /ₚ 10000) ((num 0 -ₚ num 9) /ₚ 50) (x 2)
    (x 4) (x 5) (x 0 +ₚ num 2 /ₚ 9) (x 1)

def follow {S : Type} [Engine S] (x : Fin 6 → S) : Input S :=
  node (x 0) (num 2419 /ₚ 10000) ((num 0 -ₚ num 9) /ₚ 50) (x 3)
    (x 4 +ₚ num 2 *ₚ x 1 *ₚ x 5) (num 0 -ₚ x 5) (x 0 +ₚ num 2 /ₚ 9) (x 1)

def system {S : Type} [Engine S] (x : Fin 6 → S) (i : Fin 6) :=
  if i=0 then balance (lead x)
  else gap 18 (8+2*i.val) (lead x) (follow x)

def terminal {S : Type} [Engine S] (x : Fin 6 → S) :=
  gap 20 20 (lead x) (follow x)

section
variable {S T₀ : Type} [Engine S] [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {x : Fin 6 → S} {y : Fin 6 → T₀} (hx : ∀ i, R (x i) (y i))

include sim hx

theorem lead_read : Reads R (lead x) (lead y) :=
  ⟨sim.nat 1,hx 1,hx 2,sim.nat 0,sim.nat 0,hx 4,hx 5,
   sim.plus (hx 0) (sim.by_nat 9 (sim.nat 2)),hx 0,
   sim.by_nat 50 (sim.minus (sim.nat 0) (sim.nat 9)),sim.by_nat 10000 (sim.nat 2419)⟩

theorem follow_read : Reads R (follow x) (follow y) :=
  ⟨sim.nat 1,hx 1,hx 3,sim.nat 0,sim.nat 0,
   sim.plus (hx 4) (sim.times (sim.times (sim.nat 2) (hx 1)) (hx 5)),
   sim.minus (sim.nat 0) (hx 5),sim.plus (hx 0) (sim.by_nat 9 (sim.nat 2)),hx 0,
   sim.by_nat 50 (sim.minus (sim.nat 0) (sim.nat 9)),sim.by_nat 10000 (sim.nat 2419)⟩

theorem system_read (i : Fin 6) : R (system x i) (system y i) := by
  unfold system
  split
  · exact balance_read sim (lead_read sim hx)
  exact gap_read sim (lead_read sim hx) (follow_read sim hx) (by omega : 8+2*i.val ≤ 18)

end

def equations : Circuit 6 6 where
  run := system
  sound sim _ _ hx := system_read sim hx

end Known

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
