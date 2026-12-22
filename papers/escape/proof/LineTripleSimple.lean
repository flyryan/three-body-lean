import LineTriplePlace

/-! At a single linear divisor the weighted sum has precisely a simple pole -/
namespace Three.LineTriple
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {H P L : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


omit [CharZero K] [CharZero E] in
lemma simple_of_split {S : Subring E} {u r h : E} (a : Local S u) (j : r ∈ S) (w : r⁻¹ ∈ S)
    (e : r ≠ 0) (m : h ∈ S) (f : H = r*u⁻¹+h) : Simple S u H := by
  have q : u*H = r+u*h := by rw [f,mul_add,mul_left_comm,mul_inv_cancel₀ a.ne,mul_one]
  have g : ¬Multiple S u (u*H) := by
    rintro ⟨v,b,x⟩
    refine a.impossible (x:=r) ⟨_,S.sub_mem b m,?_⟩ w e
    linear_combination x-q
  have b : u*H ∈ S := q.symm ▸ S.add_mem j (S.mul_mem a.reg m)
  exact ⟨fun x => g ⟨_,S.zero_mem,by rw [x]⟩,b,(a.decide b).resolve_right g⟩

omit [CharZero K] in
lemma Good.nz (g : Good δ z b A B F) (d : Law δ) : z ≠ 0 :=
  fun e => zero_ne_one (d.zero.symm.trans (e ▸ g.dz))

theorem simple (t : LineField.Chart φ D Z δ) (g : Good δ z b A B F) :
    Simple (ringAt φ z A) (A.u φ z) (force φ z b A B F) := by
  let R := ringAt φ z A
  have m : φ (C b)+B.part φ z+F.part φ z ∈ R :=
    R.add_mem (R.add_mem (image _ (prime_X_sub_C _) _) (regular t.inj (g.nz t.dz) g.lm))
      (regular t.inj (g.nz t.dz) g.rl.symm)
  have q : φ (C A.r) ≠ 0 := (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr g.left.weight
  apply simple_of_split (cross t g.left g.dz).toLocal (image _ (prime_X_sub_C _) _)
    (fromUnits t.inj (prime_X_sub_C _) C g.left.weight) q m
  unfold force Ray.part
  ring

end
end Three.LineTriple
