import LineTripleDerivative

/-! Evaluation at one pole and regularity of the other summands -/
namespace Three.LineTriple
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {H P L : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


omit [CharZero K] [CharZero E] in
lemma same {p : K[X]} (φ : K[X] →+* E) (a : Prime p) (v : p ∣ X-C (A.a*z)) :
    atPrime φ a = ringAt φ z A := by
  have d := (a.irreducible.associated_of_dvd (prime_X_sub_C (A.a*z)).irreducible v).dvd_dvd
  ext x
  constructor
  · rintro ⟨r,s,i,g⟩
    exact ⟨r,s,fun k => i (d.1.trans k),g⟩
  rintro ⟨r,s,i,g⟩
  exact ⟨r,s,fun k => i (d.2.trans k),g⟩

omit [CharZero K] [CharZero E] in
lemma other (i : Function.Injective φ) (w : z ≠ 0) (e : A.a ≠ B.a) :
    (B.u φ z)⁻¹ ∈ ringAt φ z A := by
  apply Locus.inverse i (prime_X_sub_C (A.a*z))
  rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_X,eval_C,sub_eq_zero]
  exact fun k => e (mul_right_cancel₀ w k)

omit [CharZero K] [CharZero E] in
lemma regular (i : Function.Injective φ) (w : z ≠ 0) (e : A.a ≠ B.a) :
    B.part φ z ∈ ringAt φ z A :=
  (ringAt φ z A).mul_mem (image _ (prime_X_sub_C _) _) (other i w e)

lemma cross (t : LineField.Chart φ D Z δ) (l : A.Fixed δ) (v : δ z = 1) :
    Crossing (ringAt φ z A) (A.u φ z) D Z := by
  have e := du t l v
  refine ⟨local_at t.toParameter (prime_X_sub_C _),t.dx,t.dy,t.stableD _,t.stableZ _,e.1,?_,?_⟩
  · rw [e.2,neg_ne_zero]
    exact ((φ.comp C).injective.ne l.slope).trans_eq (map_zero (φ.comp C))
  · rw [e.2,inv_neg]
    exact (ringAt φ z A).neg_mem (fromUnits t.inj (prime_X_sub_C _) C l.slope)

end
end Three.LineTriple
