module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchLayout

/-! # Correctness of the simultaneous system -/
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

namespace Batch

section
variable {S T₀ : Type} [Engine S] [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {q : Layout} {x : q.cells S} {y : q.cells T₀} (hx : ∀ i, R (x i) (y i))
include sim hx

theorem read_input (j : q.Slot) : Reads R (systemInput q x j) (systemInput q y j) := by
  have ha : R (inner q x j) (inner q y j) := by
    unfold inner
    split
    · exact sim.minus (sim.nat 0) (hx 0)
    exact hx 0
  have hf : R (full q x j) (full q y j) := hx _
  have hr : R (share q x j) (share q y j) := hx _
  have hv : R (velocity q x j) (velocity q y j) :=
    sim.plus (sim.minus (sim.plus (hx 2) hf) (hx _)) (sim.times (hx 1) (sim.minus (hx 0) ha))
  exact ⟨sim.nat 1,hx 1,hx _,sim.nat 0,sim.nat 0,hv,ha,hf,sim.times hf hr,hx _,
    sim.times (hx 1) hr⟩

theorem read_system (i : Fin q.dim) : R (system q x i) (system q y i) := by
  have hu := read_input sim hx 0
  unfold system
  split
  · exact shape_read sim (read_input sim hx _)
  split
  · exact sim.minus (sim.minus hu.g hu.h) (sim.by_nat 9 (sim.nat 2))
  split
  · exact sim.minus (sim.times (sim.nat 400) (hx 0)) (sim.nat q.pin)
  exact gap_read sim hu (read_input sim hx _) (q.below _)

end

def equations (q : Layout) : Circuit q.dim q.dim where
  run := system q
  sound sim _ _ hx := read_system sim hx

variable {q : Layout} {x : q.cells ℝ}

/-- The numerical assertions about each branch will be checked separately. -/
structure Root (q : Layout) (x : q.cells ℝ) : Prop where
  vanishes : ∀ i, system q x i=0

theorem solve_system {j : Plan q.dim} (hf : j.Fits) (hr : CenterOK j (equations q))
    (hc : ∀ k, Checked j (equations q) k) :
    ∃ x : q.cells ℝ, (∀ i, Holds bits (j.region i) (x i)) ∧ Root q x := by
  obtain ⟨x,hx,h⟩ := Cluster.solve hf hr hc
  exact ⟨x,hx,⟨h⟩⟩

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
