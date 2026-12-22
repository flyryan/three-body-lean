import LineRealKinetic

/-! Extend physical time, keeping the two complex coordinates conjugate -/
namespace Three.LineReal
noncomputable section
open ZPlane LineChart LineKinetic LineConstants LineNormals ComplexConjugate
variable {E L : Type*} [Field E] [Field L] {c : ℝ →+* E} {e : E →+* L} {j : ℂ →+* L} {a w : ℂ} {h r s t : ℝ} {x y u v : E} {F : E → E} {D : L → L}


structure Lift (e : E →+* L) (j : ℂ →+* L) (F : E → E) (D : L → L) : Prop where
  law : Law D
  extends_real : ∀ z, D (e z) = e (F z)
  fixed : ∀ z, D (j z) = 0

lemma Lift.up (d : Lift e j F D) (x y : E) :
    D (LineReal.up e j x y) = LineReal.up e j (F x) (F y) := by
  rw [LineReal.up,d.law.add,prodD d.law,d.fixed,d.extends_real,d.extends_real,
    zero_mul,zero_add,LineReal.up]

lemma Lift.down (d : Lift e j F D) (x y : E) :
    D (LineReal.down e j x y) = LineReal.down e j (F x) (F y) := by
  rw [LineReal.down,d.law.sub,prodD d.law,d.fixed,d.extends_real,d.extends_real,
    zero_mul,zero_add,LineReal.down]

lemma half [CharZero L] (d : Law D) (z : L) : D (z/2) = D z / 2 := by
  have b : D (2:L) = 0 := by rw [←one_add_one_eq_two,d.add,d.one,add_zero]
  have k := prodD d 2 (z/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:L) ≠ 0),b,zero_mul,zero_add] at k
  rw [k,mul_div_cancel_left₀ _ (by norm_num : (2:L) ≠ 0)]

lemma fixed_i [CharZero L] (j : ℂ →+* L) (d : Law D) : D (j Complex.I) = 0 := by
  have u := (isq j).trans (show (-1:L) = -1 from rfl)
  rw [sq] at u
  exact d.root (r := j Complex.I)
    (by change D (_ * _) = 0; rw [u,d.neg,d.one,neg_zero]) (by rw [u];exact neg_ne_zero.mpr one_ne_zero)

lemma Place.extension [CharZero L] (b : Place c e j) (d : Law F) (g : ∀ r, F (c r) = 0) :
    ∃ D, Lift e j F D := by
  obtain ⟨D,f,m⟩ := extend_rule e.injective (d.post e)
  refine ⟨D,f,m,fun z => ?_⟩
  rw [b.coord z,up,f.add,prodD f,fixed_i j f,m,m]
  simp only [Function.comp_apply,g,map_zero,mul_zero,zero_mul,add_zero]

end
end Three.LineReal
