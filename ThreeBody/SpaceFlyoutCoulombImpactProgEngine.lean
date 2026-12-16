module

public import ThreeBody.SpaceFlyoutCoulombImpactRowMap

/-! # Arithmetic interpretations for all orders of the contact series -/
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
/-- Only arithmetic on positive integer denominators is needed for the
Newtonian contact recurrence. No laws are imposed on the computational
type. They enter through a simulation relation. -/
class Engine (S : Type) where
  num : ℕ → S
  add : S → S → S
  sub : S → S → S
  mul : S → S → S
  byNat : S → ℕ → S

instance rat : Engine ℚ := ⟨Nat.cast, (· + ·), (· - ·), (· * ·), fun x n => x/n⟩

noncomputable instance exactReal : Engine ℝ :=
  ⟨Nat.cast, (· + ·), (· - ·), (· * ·), fun x n => x/n⟩

open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat

variable {S T₀ : Type} [Engine S] [Engine T₀]

/-- The same eleven physical quantities as in Data. -/
structure Input (S : Type) where
  I : S
  Λ : S
  z : S
  p : S
  y : S
  V : S
  a : S
  g : S
  h : S
  w : S
  r : S

def input (b : Data) : Input ℝ :=
  ⟨b.I,b.Λ,b.z,b.p,b.y,b.V,b.a,b.g,b.h,b.w,b.r⟩

/-- All the information retained from a single coefficient index. -/
structure Layer (S : Type) where
  a : S
  b : S
  c : S
  d : S
  e : S
  f : S
  g : S
  h : S
  i : S
  j : S
  p : S
  core : S
  tilt : S
  recoil : S
  outer : S
  sqMean : S
  sqDiff : S
  mean : S
  drift : S

/-- Compatibility from one interpretation of the arithmetic to another.
This will give both exact evaluation and error enclosures. -/
structure Sim (R : S → T₀ → Prop) : Prop where
  nat (n : ℕ) : R (num n) (num n)
  plus {x y : S} {u v : T₀} : R x u → R y v → R (x +ₚ y) (u +ₚ v)
  minus {x y : S} {u v : T₀} : R x u → R y v → R (x -ₚ y) (u -ₚ v)
  times {x y : S} {u v : T₀} : R x u → R y v → R (x *ₚ y) (u *ₚ v)
  by_nat {x : S} {u : T₀} (n : ℕ) : R x u → R (x /ₚ n) (u /ₚ n)

structure Reads (R : S → T₀ → Prop) (u : Input S) (v : Input T₀) : Prop where
  I : R u.I v.I
  Λ : R u.Λ v.Λ
  z : R u.z v.z
  p : R u.p v.p
  y : R u.y v.y
  V : R u.V v.V
  a : R u.a v.a
  g : R u.g v.g
  h : R u.h v.h
  w : R u.w v.w
  r : R u.r v.r

structure Agrees (R : S → T₀ → Prop) (u : Layer S) (v : Layer T₀) : Prop where
  a : R u.a v.a
  b : R u.b v.b
  c : R u.c v.c
  d : R u.d v.d
  e : R u.e v.e
  f : R u.f v.f
  g : R u.g v.g
  h : R u.h v.h
  i : R u.i v.i
  j : R u.j v.j
  p : R u.p v.p
  core : R u.core v.core
  tilt : R u.tilt v.tilt
  recoil : R u.recoil v.recoil
  outer : R u.outer v.outer
  sqMean : R u.sqMean v.sqMean
  sqDiff : R u.sqDiff v.sqDiff
  mean : R u.mean v.mean
  drift : R u.drift v.drift

theorem rat_ok : Sim (fun (x : ℚ) (y : ℝ) => (x:ℝ)=y) := by
  constructor <;> intros <;> simp_all [num,Engine.add,Engine.sub,Engine.mul,Engine.byNat]

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
