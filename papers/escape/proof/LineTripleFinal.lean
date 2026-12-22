import LineTripleFinite

/-! Determine the cofactor and the first coefficient for the three-divisor force -/
namespace Three.LineTriple
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {H P L : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


omit [CharZero K] [CharZero E] in
lemma bounded (j : Function.Injective φ) (z : K) (A : Ray K) :
    limit φ (A.part φ z) 0 := by
  rw [Ray.part,Ray.u,map_sub,←div_eq_mul_inv]
  exact limit.fraction j _ _

omit [CharZero K] [CharZero E] in
lemma value (j : Function.Injective φ) (z b : K) (A B F : Ray K) :
    limit φ (force φ z b A B F) b := by
  simpa only [force,add_zero] using ((((limit.scalar φ b).add (bounded j z A)).add
    (bounded j z B)).add (bounded j z F))

theorem form (t : LineField.Chart φ D Z δ) (g : Good δ z b A B F)
    (q : Recurrence D Z (force φ z b A B F) N c) :
    ∃ d k : K, d ≠ 0 ∧ cofactor Z (force φ z b A B F) N c = φ (C (b * ratio δ d)) ∧
      force φ z b A B F * c 1 =
        φ (C (b * ratio δ d))*φ X + φ (C k) + (N:E)*sum φ z A B F :=
  LineField.form t (finite t g) (simple t g).ne (value t.inj _ _ _ _ _) q (primitive t g)

end
end Three.LineTriple
