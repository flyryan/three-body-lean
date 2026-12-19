module

public import Tilt.Model

/-! The only elimination identity needed. In the second size equation clear the
denominators twice, then collect just the coefficient of degree zero in v. -/
@[expose] public section
noncomputable section
namespace Tilt
variable {F : Type} [Field F] {D : Derivation ℤ F F} {w v R a b c A B : F}

theorem differentiated (spin : w*v = c) :
    v^2 * D w = v * D c - c * D v := by
  rw [← spin,D.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem twice (spin : w*v = c) :
    v^3 * D (D w) = v^2 * D (D c) - 2 * (v * D c - c * D v) * D v - v * c * D (D v) := by
  rw [← spin]
  simp only [D.leibniz,smul_eq_mul,map_add]
  ring

def lower (D : Derivation ℤ F F) (R v c A B a b : F) :=
  2 * R * (v * D (D c) - 2 * D c * D v - c * D (D v) + 2 * c * B * (D v + A)) +
    v * (v * D c - c * D v) + a*c*v + b*v^2

theorem obstruction (spin : w*v = c) (dv : D v = A + B*v)
    (size : 2*R*D (D w) + v * D w + a*w + b = 0) :
    4*R*c*A^2 + v * lower D R v c A B a b = 0 := by
  unfold lower
  linear_combination (norm := ring)
    v^3 * size - 2*R * twice (D:=D) spin - v^2 * differentiated (D:=D) spin -
      a*v^2 * spin - 4*R*c*(D v+A) * dv

theorem reciprocal (spin : w*v = c) (dv : D v = A + B*v)
    (size : 2*R*D (D w) + v * D w + a*w + b = 0) (nv : v ≠ 0)
    (na : 4*R*c*A^2 ≠ 0) :
    v⁻¹ = -(4*R*c*A^2)⁻¹ * lower D R v c A B a b := by
  have h := obstruction spin dv size
  apply (mul_left_cancel₀ nv)
  rw [mul_inv_cancel₀ nv]
  rw [mul_left_comm, show v * lower D R v c A B a b = -(4*R*c*A^2) by
    linear_combination h]
  rw [neg_mul_neg,inv_mul_cancel₀ na]

end Tilt
