module

public import ThreeBody.SpaceFlyoutCoulombImpactProgAgree

/-! # Shared tables of coefficients at arbitrary finite order -/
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
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat

variable {S T₀ : Type} [Engine S] [Engine T₀]

/-- Each update sees the completed prefix, with no recursion inside
the arithmetic. The fallback is never used at a required index. -/
def fetch (u : Input S) (a : Array (Layer S)) : Table S :=
  fun i => a[i]?.getD (seed u)

def fill (u : Input S) : ℕ → Array (Layer S)
  | 0 => #[seed u]
  | n+1 =>
    let v := fill u n
    v.push (step u (fetch u v) (n+1))

def book (u : Input S) (n : ℕ) := fetch u (fill u n)

/-- For j≤n this is the coefficient of degree j about contact.
The single array retained by this function is shared by all j. -/
def batch (u : Input S) (n : ℕ) : ℕ → S :=
  let xs := book u n
  fun j => u.I *ₚ (xs j).c +ₚ u.Λ *ₚ lag xs j 4 Layer.a

def coefficient (u : Input S) (n : ℕ) : S := batch u n n

lemma size (u : Input S) (n : ℕ) : (fill u n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fill,Array.size_push,ih]

lemma start (u : Input S) : book u 0 0=seed u := by rfl

lemma past (u : Input S) {i : ℕ} (hi : i≤n) :
    book u (n+1) i=book u n i := by
  unfold book
  rw [fill]
  simp only [fetch,Array.getElem?_push,size,ite_eq_right (show i≠n+1 by omega)]

lemma present (u : Input S) (n : ℕ) :
    book u (n+1) (n+1)=step u (book u n) (n+1) := by
  unfold book
  rw [fill]
  simp only [fetch,Array.getElem?_push,size,ite_true,Option.getD_some]

namespace Sim
variable {R : S → T₀ → Prop} (sim : Sim R)
  {u₀ : Input S} {v₀ : Input T₀} (info : Reads R u₀ v₀)
include sim info

theorem prefix_book (n : ℕ) :
    Prefix R (book u₀ n) (book v₀ n) (n+1) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i=0 := by omega
    rw [start,start]
    exact seed_sim sim info
  | succ n ih =>
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hs
    · rw [present,present]
      exact sim.agree_step info ih
    rw [past _ (Nat.lt_succ_iff.mp hs),past _ (Nat.lt_succ_iff.mp hs)]
    exact ih _ hs

theorem agree_batch {k : ℕ} (hk : k≤n) :
    R (batch u₀ n k) (batch v₀ n k) := by
  have hp := sim.prefix_book info n
  apply sim.plus (sim.times info.I (hp k (by omega)).c)
  apply sim.times info.Λ
  apply sim.back (fun i hi => hp i (by omega)) (by decide)
  exact fun h => h.a

end Sim

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
