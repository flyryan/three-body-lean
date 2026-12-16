module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterEvent

/-! # Two positive-slope records, one shared mass triple -/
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

namespace Slope

/- With ℓ=R and m₂:m₃=41:59, let the two records share the
exterior radial rate. Allow both other velocity projections to vary. -/
def lead {S : Type} [Engine S] (x : Fin 9 → S) : Input S :=
  ⟨num 1,x 1,x 2,x 6,x 7,x 4,x 5,x 0 +ₚ num 2 /ₚ 9,x 0,
    (num 0 -ₚ num 9) /ₚ 50,num 2419 /ₚ 10000⟩

def follow {S : Type} [Engine S] (x : Fin 9 → S) : Input S :=
  ⟨num 1,x 1,x 3,x 6,x 8,x 4 +ₚ num 2 *ₚ x 1 *ₚ x 5,num 0 -ₚ x 5,
    x 0 +ₚ num 2 /ₚ 9,x 0,(num 0 -ₚ num 9) /ₚ 50,num 2419 /ₚ 10000⟩

def fullGap {S : Type} [Engine S] (n k : ℕ) (u v : Input S) :=
  batch u n k -ₚ batch v n k

def index (i : Fin 9) := if i=1 then 10 else 10+i.val

def system {S : Type} [Engine S] (x : Fin 9 → S) (i : Fin 9) :=
  if i=0 then balance (lead x)
  else fullGap 18 (index i) (lead x) (follow x)

def terminal {S : Type} [Engine S] (x : Fin 9 → S) :=
  fullGap 19 19 (lead x) (follow x)

section
variable {S T₀ : Type} [Engine S] [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {x : Fin 9 → S} {y : Fin 9 → T₀} (hx : ∀ i, R (x i) (y i))

include sim in
theorem fullGap_read {u u' : Input S} {v v' : Input T₀}
    {m k : ℕ} (hu : Reads R u v) (hv : Reads R u' v') (hk : k≤m) :
    R (fullGap m k u u') (fullGap m k v v') :=
  sim.minus (sim.agree_batch hu hk) (sim.agree_batch hv hk)

include sim hx

theorem lead_read : Reads R (lead x) (lead y) :=
  ⟨sim.nat 1,hx 1,hx 2,hx 6,hx 7,hx 4,hx 5,
   sim.plus (hx 0) (sim.by_nat 9 (sim.nat 2)),hx 0,
   sim.by_nat 50 (sim.minus (sim.nat 0) (sim.nat 9)),sim.by_nat 10000 (sim.nat 2419)⟩

theorem follow_read : Reads R (follow x) (follow y) :=
  ⟨sim.nat 1,hx 1,hx 3,hx 6,hx 8,
   sim.plus (hx 4) (sim.times (sim.times (sim.nat 2) (hx 1)) (hx 5)),
   sim.minus (sim.nat 0) (hx 5),sim.plus (hx 0) (sim.by_nat 9 (sim.nat 2)),hx 0,
   sim.by_nat 50 (sim.minus (sim.nat 0) (sim.nat 9)),sim.by_nat 10000 (sim.nat 2419)⟩

theorem system_read (i : Fin 9) : R (system x i) (system y i) := by
  unfold system
  split
  · exact balance_read sim (lead_read sim hx)
  exact fullGap_read sim (lead_read sim hx) (follow_read sim hx) (by unfold index; split <;> omega : index i ≤ 18)

end

def equations : Circuit 9 9 where
  run := system
  sound sim _ _ hx := system_read sim hx

end Slope

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
