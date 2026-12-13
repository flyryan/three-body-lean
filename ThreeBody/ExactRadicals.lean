module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # Exact signs in iterated real quadratic extensions

Everything in Ops is executable. The interpretation and the correctness
proofs use real numbers. The square roots need not be independent.
-/
@[expose] public section
namespace ThreeBody.Exact

structure Ops (A : Type) where
  ofRat : ℚ → A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  neg : A → Bool

structure Correct {A : Type} (C : Ops A) (f : A → ℝ) : Prop where
  rat (u : ℚ) : f (C.ofRat u) = (u:ℝ)
  add (x y : A) : f (C.add x y) = f x + f y
  sub (x y : A) : f (C.sub x y) = f x - f y
  mul (x y : A) : f (C.mul x y) = f x * f y
  neg (x : A) : C.neg x = true ↔ f x < 0

def rational : Ops ℚ :=
  ⟨id,(·+·),(·-·),(·*·),fun x => decide (x < 0)⟩

theorem rational_correct : Correct rational (fun x => (x:ℝ)) where
  rat _ := rfl
  add x y := Rat.cast_add x y
  sub x y := Rat.cast_sub x y
  mul x y := Rat.cast_mul x y
  neg x := by simp [rational]

variable {A : Type}

/-- The last operation tests x + y√u < 0 by comparing squares
only if the two summands can have different signs. -/
def Ops.extend (C : Ops A) (u : ℚ) : Ops (A × A) where
  ofRat r := (C.ofRat r,C.ofRat 0)
  add x y := (C.add x.1 y.1,C.add x.2 y.2)
  sub x y := (C.sub x.1 y.1,C.sub x.2 y.2)
  mul x y :=
    (C.add (C.mul x.1 y.1) (C.mul (C.ofRat u) (C.mul x.2 y.2)),
     C.add (C.mul x.1 y.2) (C.mul x.2 y.1))
  neg p :=
    let a := C.mul p.1 p.1
    let b := C.mul (C.ofRat u) (C.mul p.2 p.2)
    if C.neg p.1 then
      if C.neg p.2 then true else C.neg (C.sub b a)
    else
      if C.neg p.2 then C.neg (C.sub a b) else false

noncomputable def value (f : A → ℝ) (u : ℚ) (x : A × A) :=
  f x.1 + f x.2 * Real.sqrt u

lemma signs {x y r : ℝ} (hr : 0 ≤ r) :
    (if x < 0 then (if y < 0 then True else r*(y*y)-x*x < 0)
      else (if y < 0 then x*x-r*(y*y) < 0 else False)) ↔
        x+y*Real.sqrt r < 0 := by
  have hs := Real.sqrt_nonneg r
  have he : (y*Real.sqrt r)^2 = r*(y*y) := by rw [mul_pow,Real.sq_sqrt hr]; ring
  by_cases hx : x < 0
  · rw [ite_eq_left hx]
    by_cases hy : y < 0
    · rw [ite_eq_left hy,true_iff]
      exact add_neg_of_neg_of_nonpos hx (mul_nonpos_of_nonpos_of_nonneg hy.le hs)
    rw [ite_eq_right hy,← he,← sq,← neg_sq x,sub_neg,
      sq_lt_sq₀ (mul_nonneg (not_lt.mp hy) hs) (neg_nonneg.mpr hx.le)]
    exact ⟨fun h => by linarith only [h],fun h => by linarith only [h]⟩
  rw [ite_eq_right hx]
  by_cases hy : y < 0
  · rw [ite_eq_left hy,← he,← sq,← neg_sq (y*Real.sqrt r),sub_neg,
      sq_lt_sq₀ (not_lt.mp hx) (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hy.le hs))]
    exact ⟨fun h => by linarith only [h],fun h => by linarith only [h]⟩
  rw [ite_eq_right hy,false_iff]
  exact not_lt.mpr (add_nonneg (not_lt.mp hx) (mul_nonneg (not_lt.mp hy) hs))

theorem Correct.extend {C : Ops A} {f : A → ℝ} (h : Correct C f) {u : ℚ}
    (hu : 0 ≤ u) : Correct (C.extend u) (value f u) where
  rat x := by simp [Ops.extend,value,h.rat]
  add x y := by simp only [Ops.extend,value,h.add];ring
  sub x y := by simp only [Ops.extend,value,h.sub];ring
  mul x y := by
    simp only [Ops.extend,value,h.add,h.mul,h.rat]
    linear_combination -(f x.2*f y.2) * Real.sq_sqrt (show 0 ≤ (u:ℝ) by exact_mod_cast hu)
  neg p := by
    rw [value,← signs (show 0 ≤ (u:ℝ) by exact_mod_cast hu)]
    simp only [Ops.extend,h.neg]
    split_ifs <;> simp [h.neg,h.sub,h.mul,h.rat]

end ThreeBody.Exact
