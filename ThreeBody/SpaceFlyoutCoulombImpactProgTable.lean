module

public import ThreeBody.SpaceFlyoutCoulombImpactProgEngine

/-! # Finite convolutions using only lower-order entries -/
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

/-- Integer difference denominators can be negative at small orders. -/
def quotient (w₀ : S) (n k : ℕ) : S :=
  if k≤n then w₀ /ₚ (n-k) else (num 0 -ₚ w₀) /ₚ (k-n)

def totalOf (v₀ : ℕ → S) : ℕ → S
  | 0 => num 0
  | i+1 => totalOf v₀ i +ₚ v₀ i

abbrev Table (S : Type) := ℕ → Layer S

def lag (l : Table S) (n k : ℕ) (f₀ : Layer S → S) : S :=
  if k≤n then f₀ (l (n-k)) else num 0

def middle (l : Table S) (n : ℕ) (f₀ g₀ : Layer S → S) : S :=
  totalOf (fun i => f₀ (l (i+1)) *ₚ g₀ (l (n-(i+1)))) (n-1)

def adjust (l : Table S) (n : ℕ) (f₀ g₀ : Layer S → S) : S :=
  totalOf (fun i => num (2*n+(i+1)) *ₚ f₀ (l (i+1)) *ₚ g₀ (l (n-(i+1)))) (n-1)

lemma quotient_real (x₀ : ℝ) (n k : ℕ) :
    quotient x₀ n k=x₀/((n:ℝ)-k) := by
  unfold quotient
  split
  · rename_i h
    change x₀/((n-k:ℕ):ℝ)=_
    rw [Nat.cast_sub h]
  · rename_i h
    change ((0:ℕ)-x₀)/((k-n:ℕ):ℝ)=_
    rw [Nat.cast_sub (le_of_not_ge h), Nat.cast_zero, zero_sub,←neg_sub (n:ℝ) (k:ℝ),
      neg_div_neg_eq]

lemma total_real (v₀ : ℕ → ℝ) (n : ℕ) :
    totalOf v₀ n=∑ k∈Finset.range n, v₀ k := by
  induction n with
  | zero => simp [totalOf,num]
  | succ n ih =>
    change totalOf v₀ n + v₀ n=_
    rw [ih,Finset.sum_range_succ]

lemma lag_real (l : Table ℝ) (n k : ℕ) (f₀ : Layer ℝ → ℝ) :
    lag l n k f₀=offset k (fun i => f₀ (l i)) n := by
  simp [lag,offset,num]

lemma middle_real (l : Table ℝ) (n : ℕ) (f₀ g₀ : Layer ℝ → ℝ) :
    middle l n f₀ g₀=mid (fun i => f₀ (l i)) (fun i => g₀ (l i)) n := by
  rw [middle,total_real]
  rfl

lemma adjust_real (l : Table ℝ) (n : ℕ) (f₀ g₀ : Layer ℝ → ℝ) :
    adjust l n f₀ g₀=correction (fun i => f₀ (l i)) (fun i => g₀ (l i)) n := by
  simp only [adjust,total_real,correction,num,Engine.mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_one]

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
