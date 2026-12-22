import LineFlexField

/-! Recover a change in one of the actual real velocity components -/
namespace Three.LineFlex
noncomputable section
open ZPlane LineReal LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D W : L → L}


variable [CharZero L]

lemma coordinates (e : E →+* L) (j : ℂ →+* L) (d : Law W) (x y : E) :
    W (up e j x y) = W (e x) + j Complex.I * W (e y) ∧
    W (down e j x y) = W (e x) - j Complex.I * W (e y) := by
  rw [up,down,d.add,d.sub,prodD d,fixed_i j d,zero_mul,zero_add]
  exact ⟨rfl,rfl⟩

lemma stationary (d : Law W) (a : W (up e j x y) = 0) (b : W (down e j x y) = 0) :
    W (e x) = 0 ∧ W (e y) = 0 := by
  rw [(coordinates e j d x y).1] at a
  rw [(coordinates e j d x y).2] at b
  have h : j Complex.I ≠ 0 := (map_ne_zero_iff j j.injective).mpr Complex.I_ne_zero
  constructor
  · linear_combination (a + b) / 2
  exact (mul_eq_zero.mp (show j Complex.I * W (e y) = 0 by
    linear_combination (a - b) / 2)).resolve_left h

lemma moves (d : Law W) (k : down e j u v / 2 ≠ 0)
    (w : W (up e j u v / 2 / (down e j u v / 2)) ≠ 0) :
    W (e u) ≠ 0 ∨ W (e v) ≠ 0 := by
  by_contra! a
  apply w
  rw [div_eq_mul_inv,prodD d,LineResidue.inv d k,half d,half d,(coordinates e j d u v).1,
    (coordinates e j d u v).2,a.1,a.2]
  ring

end
end Three.LineFlex
