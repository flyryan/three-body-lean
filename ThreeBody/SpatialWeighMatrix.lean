module

public import ThreeBody.SpatialSideIsolated

/-! # The determinant governing recovery of the three gravitational parameters -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

variable {A B C x y z u v w p q r a b c : ℝ}

/-- A,B,C are squared side lengths. x,y,z will be their inverse cubes of length.
The variables are independent in the determinant identity. -/
def response (A B C x y z : ℝ) :=
  A*x - (A+B-C)*y/2 - (A+C-B)*z/2

def area (A B C : ℝ) := 4*A*B-(C-A-B)^2

def variation (A B C x y z : ℝ) :=
  z*(A+B-C)*(x-y)^2 + x*(B+C-A)*(y-z)^2 + y*(C+A-B)*(z-x)^2

def determinant (a b c x y z : ℝ) := a*b*c - x*b*c - y*c*a - z*a*b

theorem factorization (A B C x y z : ℝ) :
    8 * determinant (response A B C x y z) (response B C A y z x) (response C A B z x y)
      (A*x) (B*y) (C*z) = area A B C * variation A B C x y z := by
  unfold determinant response area variation
  ring

/-- A zero determinant is necessary for a nontrivial null vector.
The equations avoid division by any one response, which can be zero. -/
lemma kernel_first (h : a*u = x*(u+v+w)) (g : b*v = y*(u+v+w))
    (k : c*w = z*(u+v+w)) : determinant a b c x y z * u = 0 := by
  unfold determinant
  linear_combination (b*c-y*c-z*b)*h + x*c*g + x*b*k

lemma kernel_unique (h : a*u = x*(u+v+w)) (g : b*v = y*(u+v+w))
    (k : c*w = z*(u+v+w)) (hd : determinant a b c x y z ≠ 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hv : determinant b c a y z x ≠ 0 := by
    rw [show determinant b c a y z x = determinant a b c x y z by unfold determinant; ring]
    exact hd
  have hw : determinant c a b z x y ≠ 0 := by
    rw [show determinant c a b z x y = determinant a b c x y z by unfold determinant; ring]
    exact hd
  have e : u+v+w = v+w+u := by ring
  have f : v+w+u = w+u+v := by ring
  refine ⟨(mul_eq_zero.mp (kernel_first h g k)).resolve_left hd,?_⟩
  rw [e] at h g k
  refine ⟨(mul_eq_zero.mp (kernel_first g k h)).resolve_left hv,?_⟩
  rw [f] at h g k
  exact (mul_eq_zero.mp (kernel_first k h g)).resolve_left hw

end ThreeBody.Space.Weighing
