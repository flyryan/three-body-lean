import LineRealGap

/-! The complex kinetic product and shape determinant -/
namespace Three.LineReal
noncomputable section
open ZPlane LineChart LineKinetic LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D : L → L}


lemma norm (e : E →+* L) (j : ℂ →+* L) (u v : E) :
    up e j u v * down e j u v = e (u^2+v^2) := by
  rw [up,down,←sq_sub_sq,map_add,map_pow,map_pow,mul_pow,isq]
  ring

variable [CharZero L]
lemma determinant (e : E →+* L) (j : ℂ →+* L) (x y u v : E) :
    up e j u v / 2 * down e j x y - down e j u v / 2 * up e j x y =
      j Complex.I * e (x*v-y*u) := by
  simp only [up,down,map_sub,map_mul]
  ring

lemma Place.energy (b : Place c e j) (d : System c x y u v F h a w r s t)
    (k : LineNormals.independent a w) :
    up e j u v/2 * (down e j u v/2) = j ((h:ℂ)/2) +
      value j (up e j x y) (down e j x y) (ray a r) +
      value j (up e j x y) (down e j x y) (ray w s) +
      value j (up e j x y) (down e j x y) (ray (a+w) t) := by
  rw [div_mul_div_comm,norm,d.energy,(b.values k.left d.nz.1 r).1,
    (b.values k.flip.left d.nz.2.1 s).1,(b.values k.last.left d.nz.2.2 t).1,
    map_div₀,b.real,map_ofNat,map_mul,map_ofNat,map_add,map_add,map_add]
  ring

end
end Three.LineReal
