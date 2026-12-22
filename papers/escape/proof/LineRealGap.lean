import LineRealModel

/-! Relate a real directed gap to its complex pole -/
namespace Three.LineReal
noncomputable section
open ZPlane LineChart LineKinetic LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D : L → L}


variable [CharZero L] (b : Place c e j)
include b

omit [CharZero L] in
lemma Place.denominator (x y : E) (a : ℂ) :
    j (conj a) * up e j x y + j a * down e j x y = 2 * e (gap c x y a) := by
  rw [b.conjugate,b.coord a,up,down,up,down,gap,map_add,map_mul,map_mul]
  linear_combination -2 * (e (c a.im)) * e y * isq j

omit [CharZero L] in
lemma Place.diff (x y : E) (g : a ≠ 0) (r : ℝ) :
    up e j x y - j (ray a r).a * down e j x y =
      2 * e (gap c x y a) / j (conj a) := by
  have k := (map_ne_zero_iff j j.injective).mpr (show conj a ≠ 0 by simpa using g)
  simp only [ray,map_div₀,map_neg]
  rw [eq_div_iff k,←b.denominator]
  field_simp
  ring

lemma Place.values (g : a ≠ 0) (n : gap c x y a ≠ 0) (r : ℝ) :
    value j (up e j x y) (down e j x y) (ray a r) = e (pot c x y a r)/2 ∧
    4*dz j (up e j x y) (down e j x y) (ray a r) = up e j (ax c x y a r) (ay c x y a r) ∧
    4*dx j (up e j x y) (down e j x y) (ray a r) = down e j (ax c x y a r) (ay c x y a r) := by
  have k := (map_ne_zero_iff j j.injective).mpr (show conj a ≠ 0 by simpa using g)
  have l := (map_ne_zero_iff e e.injective).mpr n
  simp only [LineKinetic.value,dz,dx,b.diff x y g]
  simp only [ray,pot,ax,ay,up,down,map_div₀,map_neg,map_mul,map_pow,b.real,inv_div]
  refine ⟨by field_simp,?_,?_⟩
  · rw [b.coord a,up]
    field_simp
    ring
  field_simp
  rw [b.conjugate,down]
  ring

end
end Three.LineReal
