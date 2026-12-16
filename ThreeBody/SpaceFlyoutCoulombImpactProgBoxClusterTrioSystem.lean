module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterNode

/-! # Three sets of masses under one conserved measurement -/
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

namespace Trio

/- The first two inputs share all supplied quantities. For the third
change the sign of the inner energy. The Boolean selects which one of
the total energy (true) or angular momentum (false) stays fixed. -/
section
variable {S : Type} [Engine S]

def base (x : Fin 15 → S) := x 0 +ₚ (num 2 /ₚ 9)

def changed (keep : Bool) (x : Fin 15 → S) :=
  base x -ₚ ((num 2 *ₚ x 10 *ₚ x 9) /ₚ (if keep then 9 else 1))

def speed3 (keep : Bool) (x : Fin 15 → S) :=
  x 8 -ₚ base x +ₚ changed keep x +ₚ num 2 *ₚ x 10 *ₚ x 9

def ia (x : Fin 15 → S) :=
  node (x 0) (x 2) (x 4) (x 6) (x 8) (x 9) (base x) (x 10)

def ib (x : Fin 15 → S) :=
  node (x 1) (x 3) (x 5) (x 7) (x 8) (x 9) (base x) (x 10)

def ic (keep : Bool) (x : Fin 15 → S) :=
  node (x 11) (x 12) (x 13) (x 14) (speed3 keep x) (num 0 -ₚ x 9) (changed keep x) (x 10)

def system (keep : Bool) (x : Fin 15 → S) (i : Fin 15) : S :=
  if i=0 then balance (ia x)
  else if i=1 then balance (ib x)
  else if i=2 then balance (ic keep x)
  else if i=3 then square (ia x) -ₚ num 1
  else if i=4 then shape (ib x)
  else if i=5 then shape (ic keep x)
  else if i=6 then x 1 -ₚ num 2 *ₚ x 0
  else if i.val<11 then gap 16 (10+2*(i.val-7)) (ia x) (ib x)
  else gap 16 (10+2*(i.val-11)) (ia x) (ic keep x)

variable {T₀ : Type} [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {x : Fin 15 → S} {y : Fin 15 → T₀} (hx : ∀ i, R (x i) (y i))
include sim hx

theorem base_read : R (base x) (base y) :=
  sim.plus (hx 0) (sim.by_nat 9 (sim.nat 2))

theorem read_a : Reads R (ia x) (ia y) :=
  ⟨sim.nat 1,hx 10,hx 6,sim.nat 0,sim.nat 0,hx 8,hx 9,base_read sim hx,hx 0,hx 4,hx 2⟩

theorem read_b : Reads R (ib x) (ib y) :=
  ⟨sim.nat 1,hx 10,hx 7,sim.nat 0,sim.nat 0,hx 8,hx 9,base_read sim hx,hx 1,hx 5,hx 3⟩

theorem read_c (keep : Bool) : Reads R (ic keep x) (ic keep y) := by
  have b₀ := base_read sim hx
  have m := sim.times (sim.times (sim.nat 2) (hx 10)) (hx 9)
  have g₀ := sim.minus b₀ (sim.by_nat (if keep then 9 else 1) m)
  exact ⟨sim.nat 1,hx 10,hx 14,sim.nat 0,sim.nat 0,
    sim.plus (sim.plus (sim.minus (hx 8) b₀) g₀) m,sim.minus (sim.nat 0) (hx 9),
    g₀,hx 11,hx 13,hx 12⟩

theorem system_read (keep : Bool) (i : Fin 15) : R (system keep x i) (system keep y i) := by
  have ha := read_a sim hx
  have hb := read_b sim hx
  have hc := read_c sim hx keep
  unfold system
  split
  · exact balance_read sim ha
  split
  · exact balance_read sim hb
  split
  · exact balance_read sim hc
  split
  · exact sim.minus (square_read sim ha) (sim.nat 1)
  split
  · exact shape_read sim hb
  split
  · exact shape_read sim hc
  split
  · exact sim.minus (hx 1) (sim.times (sim.nat 2) (hx 0))
  split
  · exact gap_read sim ha hb (by omega)
  exact gap_read sim ha hc (by omega)

end

def equations (keep : Bool) : Circuit 15 15 where
  run := system keep
  sound sim _ _ hx := system_read sim hx keep

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
