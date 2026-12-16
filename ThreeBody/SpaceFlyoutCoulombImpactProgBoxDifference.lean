module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxArithmetic

/-! # Exact secant enclosures for all arithmetic circuits -/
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
/-- An enclosure of a value and one divided-difference coefficient.
Separate computations may be used for the different columns. -/
structure Duo where
  val : Ball
  slope : Ball
  deriving Repr

def duoMul (a b : Duo) : Duo :=
  ⟨times bits a.val b.val,
   plus (times bits a.slope b.val) (times bits b.slope a.val)⟩

instance duoEngine : Engine Duo where
  num n := ⟨integer n,integer 0⟩
  add a b := ⟨plus a.val b.val,plus a.slope b.slope⟩
  sub a b := ⟨minus a.val b.val,minus a.slope b.slope⟩
  mul := duoMul
  byNat a n := ⟨divide a.val n, divide a.slope n⟩

scoped instance functions {S K : Type} [Engine S] : Engine (K → S) where
  num n _ := num n
  add f g k := f k +ₚ g k
  sub f g k := f k -ₚ g k
  mul f g k := f k *ₚ g k
  byNat f n k := f k /ₚ n

lemma evaluate {S K : Type} [Engine S] (i : K) :
    Sim (fun (f : K → S) (y : S) => f i = y) where
  nat _ := rfl
  plus u v := by rw [←u,←v];rfl
  minus u v := by rw [←u,←v];rfl
  times u v := by rw [←u,←v];rfl
  by_nat n h := by rw [←h];rfl

abbrev Point (d : ℕ) := Fin d → ℝ

/-- On a box of radius ρ, the difference of any two values has an exact
linear representation, with each coefficient in its own interval.
No derivative or continuity premise is necessary. -/
structure Tracks {d : ℕ} (ρ : ℝ) (z : Fin d → Duo) (f : Point d → ℝ) : Prop where
  val : ∀ x, ‖x‖≤ρ → ∀ i, Holds bits (z i).val (f x)
  diff : ∀ x y, ‖x‖≤ρ → ‖y‖≤ρ →
    ∃ a : Point d, (∀ i, Holds bits (z i).slope (a i)) ∧
      f x-f y=∑ i, a i*(x i-y i)

lemma holds_zero : Holds bits (integer 0) 0 :=
  by simpa only [Nat.cast_zero] using contains_num 0

theorem secants {d : ℕ} (ρ : ℝ) : Sim (Tracks (d:=d) ρ) where
  nat k := by
    constructor
    · exact fun _ _ _ => contains_num _
    intro x y hx hy
    exact ⟨0,fun _ => holds_zero,by simp [num]⟩
  plus h k := by
    constructor
    · exact fun x hx i => (h.val x hx i).add (k.val x hx i)
    intro x y hx hy
    obtain ⟨a,ha,ea⟩ := h.diff x y hx hy
    obtain ⟨b,hb,eb⟩ := k.diff x y hx hy
    refine ⟨a+b,fun i => (ha i).add (hb i),?_⟩
    simp only [Engine.add,Pi.add_apply,add_mul,Finset.sum_add_distrib,←ea,←eb]
    ring
  minus h k := by
    constructor
    · exact fun x hx i => (h.val x hx i).sub (k.val x hx i)
    intro x y hx hy
    obtain ⟨a,ha,ea⟩ := h.diff x y hx hy
    obtain ⟨b,hb,eb⟩ := k.diff x y hx hy
    refine ⟨a-b,fun i => (ha i).sub (hb i),?_⟩
    simp only [Engine.sub,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,←ea,←eb]
    ring
  times := by
    intro f g u v h k
    constructor
    · exact fun x hx i => mul (h.val x hx i) (k.val x hx i)
    intro x y hx hy
    obtain ⟨a,ha,ea⟩ := h.diff x y hx hy
    obtain ⟨b,hb,eb⟩ := k.diff x y hx hy
    refine ⟨fun i => a i*v x + b i*u y,
      fun i => (mul (ha i) (k.val x hx i)).add (mul (hb i) (h.val y hy i)),?_⟩
    simp only [Engine.mul,add_mul,Finset.sum_add_distrib]
    calc
      u x*v x-u y*v y = (u x-u y)*v x+(v x-v y)*u y := by ring
      _ = _ := by rw [ea,eb,Finset.sum_mul,Finset.sum_mul];simp only [mul_right_comm]
  by_nat n h := by
    constructor
    · exact fun x hx i => div (h.val x hx i) n
    intro x y hx hy
    obtain ⟨a,ha,ea⟩ := h.diff x y hx hy
    refine ⟨fun i => a i/n,fun i => div (ha i) n,?_⟩
    simp only [Engine.byNat,←sub_div,ea,Finset.sum_div,div_mul_eq_mul_div]

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
