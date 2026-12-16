module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSystem

/-! # Strict physical and pairwise tests on the whole box -/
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
variable {S : Type} [Engine S]

def totalE (u : Input S) :=
  num 5 *ₚ u.Λ *ₚ u.a /ₚ 9 +ₚ u.V /ₚ 2 -ₚ u.g

/-- The product of the three mass fractions, multiplied by square u. -/
def weight (u : Input S) (s : S) :=
  s *ₚ (num 1 -ₚ s) *ₚ (num 1 -ₚ s) *ₚ u.r

def contrast (u v : Input S) (s t : S) :=
  weight u s *ₚ square v -ₚ weight v t *ₚ square u

end

def positive (b : Ball) := b.rad < b.mid
def away (b : Ball) := b.rad < |b.mid|

instance positiveDec (b : Ball) : Decidable (positive b) := by unfold positive; infer_instance
instance awayDec (b : Ball) : Decidable (away b) := by unfold away; infer_instance

def admissible (u : Input Ball) :=
  positive u.h ∧ positive (u.g -ₚ u.h) ∧ positive u.Λ ∧ positive u.V ∧
  positive (num 1 -ₚ u.z *ₚ u.z) ∧ positive (num 0 -ₚ totalE u)

def distinct (n : ℕ) (u v : Input Ball) (s t : Ball) :=
  away (totalE u -ₚ totalE v) ∧ away (u.V -ₚ v.V) ∧
  away (contrast u v s t) ∧ away (gap n n u v)

instance admissibleDec (u : Input Ball) : Decidable (admissible u) := by
  unfold admissible
  infer_instance

instance distinctDec (n : ℕ) (u v : Input Ball) (s t : Ball) :
    Decidable (distinct n u v s t) := by
  unfold distinct
  infer_instance

def physical (q : Layout) (y : q.cells Ball) :=
  ∀ i : q.Slot, admissible (systemInput q y i)

def comparisons (q : Layout) (y : q.cells Ball) (i : q.Slot) :=
  ∀ k : q.Slot, i<k → distinct (q.top+2) (systemInput q y i) (systemInput q y k)
    (share q y i) (share q y k)

instance physicalDec (q : Layout) (y : q.cells Ball) : Decidable (physical q y) := by
  unfold physical
  infer_instance

instance comparisonsDec (q : Layout) (y : q.cells Ball) (i : q.Slot) :
    Decidable (comparisons q y i) := by
  unfold comparisons
  infer_instance

structure Pass (q : Layout) (j : Plan q.dim) : Prop where
  fits : j.Fits
  center : CenterOK j (equations q)
  columns : ∀ k, Checked j (equations q) k
  valid : physical q j.region
  differences : ∀ i, comparisons q j.region i

theorem Pass.exists {q : Layout} {j : Plan q.dim} (h : Pass q j) :
    ∃ x : q.cells ℝ, (∀ i, Holds bits (j.region i) (x i)) ∧ Root q x :=
  solve_system h.fits h.center h.columns

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
