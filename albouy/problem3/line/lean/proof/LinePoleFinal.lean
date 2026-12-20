import LinePoleTop

/-! A collision cannot contribute a pole to a cofactor with a rational transverse primitive. -/
namespace Three.LinePole
noncomputable section
open LogPole
variable {E : Type*} [Field E] [CharZero E] {S : Subring E} {u x y b H : E} {D Z : E → E} {N i : ℕ} {c : ℕ → E}


theorem simple (a : Crossing S u D Z) (v : Simple S u H)
    (p : Recurrence D Z H N c) : u * cofactor Z H N c ∈ S := by
  unfold cofactor ratio
  rw [←mul_assoc,div_eq_mul_inv]
  exact S.mul_mem v.value (S.mul_mem (a.sy _ (regular a v p N le_rfl)) (units a v p N le_rfl).2)

theorem remove (a : Crossing S u D Z) (v : Simple S u H)
    (p : Recurrence D Z H N c) (e : D x = cofactor Z H N c) :
    cofactor Z H N c ∈ S := by
  exact Locus.residue a.dx a.sx a.reg a.ints (by rw [a.du];exact one_ne_zero)
    (by rw [a.du,inv_one];exact S.one_mem) (a.clear x) S.zero_mem (simple a v p)
    (by rw [e,zero_mul,add_zero])

end
end Three.LinePole
