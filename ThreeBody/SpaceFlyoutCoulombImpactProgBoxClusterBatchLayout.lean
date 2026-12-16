module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterNode
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterWide

/-! # A common system for simultaneous collision observations -/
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

/-- Number of alternatives to a reference system, number of matching
even terms from degree ten, sign of each inner energy, and optional
normalization of the common absolute energy parameter. -/
structure Layout where
  others : ℕ
  width : ℕ
  pos : 0 < width
  flip : Fin (others+1) → Bool
  pin : ℕ
  fits : others+2+(if pin=0 then 0 else 1)+others*width = 3+4*(others+1)

namespace Layout

abbrev Slot (q : Layout) := Fin (q.others+1)
abbrev dim (q : Layout) := 3+4*(q.others+1)
abbrev cells (q : Layout) (S : Type) := Fin q.dim → S

def first (q : Layout) := q.others+2+(if q.pin=0 then 0 else 1)
def top (q : Layout) := 8+2*q.width

lemma top_even (q : Layout) : q.top % 2=0 := by unfold top; omega

lemma below (q : Layout) (n : ℕ) : 10+2*(n%q.width) ≤ q.top := by
  have := Nat.mod_lt n q.pos
  unfold top
  omega

lemma column (q : Layout) (i : Fin q.dim) (hi : ¬i.val<q.first) :
    (i.val-q.first)/q.width < q.others := by
  have eq : q.first+q.others*q.width=q.dim := q.fits
  rw [Nat.div_lt_iff_lt_mul q.pos]
  omega

end Layout

section
variable {S : Type} [Engine S] (q : Layout) (x : q.cells S) (j : q.Slot)

def full := x ⟨3+4*j.val,by unfold Layout.dim; omega⟩
def share := x ⟨4+4*j.val,by unfold Layout.dim; omega⟩
def skew := x ⟨5+4*j.val,by unfold Layout.dim; omega⟩
def angle := x ⟨6+4*j.val,by unfold Layout.dim; omega⟩

def inner (j : q.Slot) := if q.flip j then num 0 -ₚ x 0 else x 0

def velocity (j : q.Slot) :=
  x 2 +ₚ full q x j -ₚ full q x 0 +ₚ x 1 *ₚ (x 0 -ₚ inner q x j)

def systemInput (j : q.Slot) :=
  node (full q x j *ₚ share q x j) (x 1 *ₚ share q x j) (skew q x j)
    (angle q x j) (velocity q x j) (inner q x j) (full q x j) (x 1)

def system (i : Fin q.dim) : S :=
  if h : i.val<q.others+1 then shape (systemInput q x ⟨i.val,h⟩)
  else if i.val=q.others+1 then
    let u := systemInput q x 0
    u.g -ₚ u.h -ₚ (num 2 /ₚ 9)
  else if h : i.val<q.first then num 400 *ₚ x 0 -ₚ num q.pin
  else
    let n := i.val-q.first
    let k : Fin q.others := ⟨n/q.width,q.column i h⟩
    gap q.top (10+2*(n%q.width)) (systemInput q x 0) (systemInput q x k.succ)

end

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
