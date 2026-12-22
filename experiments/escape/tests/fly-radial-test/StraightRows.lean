import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two projections at three collinear asymptotic velocities in increasing order. -/
namespace Three.StraightRows
noncomputable section
open Polynomial

def left (a b c x y : ℝ) := c*(a*(x+y)+b*y)
def right (a b c x y : ℝ) := a*(c*(x+y)+b*x)

def first (A B x y p q : ℝ) := -A*(q/2+p*y/x) + B*(p/2+q*x/y)
def second (A B x y p q : ℝ) :=
  -B*((p+q)/2+q*(x+y)/y) + (A-B)*(q/2+(p+q)*y/(x+y))
def third (A B x y p q : ℝ) :=
  (A-B)*(p/2+(p+q)*x/(x+y)) + A*((p+q)/2+p*(x+y)/x)

structure Rows (A B x y p q : ℝ) : Prop where
  poleTwo : first A B x y p q + second A B x y p q = 0
  poleOne : first A B x y p q + third A B x y p q = 0

def weight (A B x y : ℝ) := (A*y+B*x)/(x+y)

def form (A B x y : ℝ) := 3*A*B*(x+y)-(A+B)*(A*y+B*x)

variable {A B x y p q a b c : ℝ}

theorem reduce (hx : 0 < x) (hy : 0 < y) (j : Rows A B x y p q) :
    let t := weight A B x y
    (-t*y)*p + x*(t-3*B)*q = 0 ∧ y*(3*A-t)*p + t*x*q = 0 := by
  have h : 0 < x+y := by positivity
  constructor
  · rw [← mul_zero x, ← j.poleTwo]
    unfold weight first second
    field_simp
    ring
  · rw [← mul_zero y, ← j.poleOne]
    unfold weight first third
    field_simp
    ring

theorem singular (hx : 0 < x) (hy : 0 < y) (j : Rows A B x y p q)
    (nz : p≠0 ∨ q≠0) : form A B x y = 0 := by
  obtain ⟨u,v⟩ := reduce hx hy j
  let t := weight A B x y
  have h : 9*A*B-3*(A+B)*t=0 := by
    rcases nz with i | i
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') i)
      dsimp [t]
      linear_combination weight A B x y*x*u - x*(weight A B x y-3*B)*v
    · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') i)
      dsimp [t]
      linear_combination (-y)*(3*A-weight A B x y)*u - weight A B x y*y*v
  have r : t*(x+y) = A*y+B*x := div_mul_cancel₀ _ (by positivity)
  unfold form
  rw [← r]
  linear_combination (x+y)/3*h

theorem spin (ha : 0 < A) (hb : 0 < B) (hx : 0 < x) (hy : 0 < y)
    (j : Rows A B x y p q) (nz : p≠0 ∨ q≠0) : B*p+A*q ≠ 0 := by
  intro s
  have hp : p ≠ 0 := by
    intro e
    rw [e,mul_zero,zero_add] at s
    exact (nz.resolve_left (not_ne_iff.mpr e)) ((mul_eq_zero.mp s).resolve_left ha.ne')
  obtain ⟨u,v⟩ := reduce hx hy j
  let t := weight A B x y
  have r : t*(x+y) = A*y+B*x := div_mul_cancel₀ _ (by positivity)
  have e₁ : 3*B^2*x=t*(A*y+B*x) := by
    apply mul_left_cancel₀ hp
    dsimp [t]
    linear_combination A*u - x*(weight A B x y-3*B)*s
  have e₂ : 3*A^2*y=t*(A*y+B*x) := by
    apply mul_left_cancel₀ hp
    dsimp [t]
    linear_combination A*v - weight A B x y*x*s
  have k : (A*y+B*x)^2 + 3*x*y*(A-B)^2=0 := by
    linear_combination (x+y)*e₁ + (x+y)*e₂ + 2*(A*y+B*x)*r
  exact (show 0<(A*y+B*x)^2 + 3*x*y*(A-B)^2 by positivity).ne' k

def slopes (a b c : ℝ) : ℝ[X] :=
  let U := C c*(C a*(X+1)+C b)
  let V := C a*(C c*(X+1)+C b*X)
  3*U*V*(X+1)-(U+V)*(U+V*X)

theorem scaled (a b c x y : ℝ) (hy : y≠0) :
    (slopes a b c).eval (x/y) * y^3 =
      form (left a b c x y) (right a b c x y) x y := by
  simp only [slopes,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_one,eval_ofNat]
  unfold form left right
  field_simp

theorem regular (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : slopes a b c ≠ 0 := by
  have k := scaled a b c c a ha.ne'
  have e : right a b c c a=left a b c c a := by unfold right left; ring
  rw [e] at k
  have j : form (left a b c c a) (left a b c c a) c a = (left a b c c a)^2*(c+a) := by
    unfold form
    ring
  intro m
  rw [m,eval_zero,zero_mul,j] at k
  exact (show 0<(left a b c c a)^2*(c+a) by unfold left; positivity).ne k

theorem finite (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ S : Finset ℝ, ∀ x y p q : ℝ, 0<x → 0<y → p≠0 ∨ q≠0 →
      Rows (left a b c x y) (right a b c x y) x y p q → x/y ∈ S := by
  classical
  refine ⟨(slopes a b c).roots.toFinset, ?_⟩
  intro x y p q hx hy nz j
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots (regular ha hb hc)).mpr
  have k := (scaled a b c x y hy.ne').trans (singular hx hy j nz)
  exact (mul_eq_zero.mp k).resolve_right (pow_ne_zero 3 hy.ne')

theorem longitudinal (ha : 0<A) (hb : 0<B) (hx : 0<x) (hy : 0<y) :
    let u := A*y+B*x
    let v := B*(x+y)+(A-B)*y
    let w := A*(x+y)-(A-B)*x
    u-w*y/(x+y)=x*u/(x+y) ∧ 0<u-w*y/(x+y) ∧
    u-v*x/(x+y)=y*u/(x+y) ∧ 0<u-v*x/(x+y) := by
  have h : 0 < x+y := by positivity
  have k : A*y+B*x - (A*(x+y)-(A-B)*x)*y/(x+y) = x*(A*y+B*x)/(x+y) := by
    field_simp
    ring
  have l : A*y+B*x - (B*(x+y)+(A-B)*y)*x/(x+y) = y*(A*y+B*x)/(x+y) := by
    field_simp
    ring
  exact ⟨k,k.symm ▸ (by positivity),l,l.symm ▸ (by positivity)⟩
end
end Three.StraightRows

#print axioms Three.StraightRows.reduce
#print axioms Three.StraightRows.singular
#print axioms Three.StraightRows.spin
#print axioms Three.StraightRows.scaled
#print axioms Three.StraightRows.regular
#print axioms Three.StraightRows.finite
#print axioms Three.StraightRows.longitudinal
