import LineResidueCorrection

/-! The coefficient of a simple pole in a rational derivative must vanish modulo the divisor -/
namespace Three.LineResidue
noncomputable section
open ZPlane LinePole LineField LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {D Z : E → E} {a u v r h p H P Q L n x y : E} {N : ℕ} {c : ℕ → E}


theorem vanishes (w : Crossing S u D Z)
    (b : y ∈ S) (g : x ∈ S) (f : D Q = x*u⁻¹+y) : Multiple S u x := by
  have r : u*(x*u⁻¹+y) ∈ S := by
    rw [mul_add,mul_left_comm,mul_inv_cancel₀ w.ne,mul_one]
    exact S.add_mem g (S.mul_mem w.reg b)
  have e := Locus.residue w.dx w.sx w.reg w.ints (by rw [w.du];exact one_ne_zero)
    (by rw [w.du,inv_one];exact S.one_mem) (w.clear Q) S.zero_mem r
    (by rw [f,zero_mul,add_zero])
  refine ⟨_, S.sub_mem e b,?_⟩
  rw [add_sub_cancel_right,mul_left_comm,mul_inv_cancel₀ w.ne,mul_one]

omit [CharZero E] in
lemma cancel (q : Multiple S u (r*x)) (e : r ≠ 0) (g : r⁻¹ ∈ S) :
    Multiple S u x := by
  obtain ⟨t,w,k⟩ := q
  exact ⟨_,S.mul_mem g w, by rw [mul_left_comm,←k,inv_mul_cancel_left₀ e]⟩

end
end Three.LineResidue
