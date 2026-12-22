import RateBoundFinal

/-! A transverse displacement at a noncentral collinear limit forces a singular matrix. -/
namespace Three.StraightRows
noncomputable section
open Polynomial
variable {A B x y p q a b c : ℝ}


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


end
end Three.StraightRows
