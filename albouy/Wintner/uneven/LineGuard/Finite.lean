module

public import LineGuard.Special
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
noncomputable section
namespace LineGuard
open IsLocalRing

/-! A common notation for the copy of the prime field in a residue field. -/

abbrev F := ZMod 67

instance : Fact (Nat.Prime 67) := ⟨by decide⟩

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]

def prime (K : Type) [Field K] [CharP K 67] : F →+* K := ZMod.castHom (by simp) K

def Red (A : ValuationSubring ℝ) [CharP (FieldAt A) 67] (x : ℝ) (a : F) : Prop :=
  Over A x (prime (FieldAt A) a)

namespace Red
variable {x y : ℝ} {a b : F}

theorem zero : Red A 0 0 := by unfold Red;rw [map_zero];exact Over.zero
theorem one : Red A 1 1 := by unfold Red;rw [map_one];exact Over.one
theorem nat (n : ℕ) : Red A n n := by unfold Red;rw [map_natCast];exact Over.nat n

theorem add (p : Red A x a) (q : Red A y b) : Red A (x+y) (a+b) := by
  unfold Red
  rw [map_add]
  exact Over.add p q

theorem sub (p : Red A x a) (q : Red A y b) : Red A (x-y) (a-b) := by
  unfold Red
  rw [map_sub]
  exact Over.sub p q

theorem neg (p : Red A x a) : Red A (-x) (-a) := by
  unfold Red
  rw [map_neg]
  exact Over.neg p

theorem mul (p : Red A x a) (q : Red A y b) : Red A (x*y) (a*b) := by
  unfold Red
  rw [map_mul]
  exact Over.mul p q

theorem pow (p : Red A x a) (n : ℕ) : Red A (x^n) (a^n) := by
  unfold Red
  rw [map_pow]
  exact Over.pow p n

theorem div (p : Red A x a) (q : Red A y b) (h : b ≠ 0) : Red A (x/y) (a/b) := by
  unfold Red
  rw [map_div₀]
  exact Over.div p q ((map_ne_zero _).mpr h)

theorem value (p : Red A x a) (n : ℕ) (h : a=n) : Over A x n := by
  unfold Red at p
  rwa [h,map_natCast] at p

end Red

end LineGuard
