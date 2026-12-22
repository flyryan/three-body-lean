import LineCompareValue

/-! Evaluate a reciprocal from a regular nonzero value -/
namespace Three.LineCompare
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k t : K} {x y : E} {N : ℕ} {c : ℕ → E} {A B F : Ray K}


lemma Value.position (φ : K[X] →+* E) (z : K) (A : Ray K) :
    Value φ z A (φ X) (A.a*z) :=
  ⟨1,(ringAt φ z A).one_mem,by rw [Ray.u,map_sub,mul_one]⟩

lemma Value.inverse (j : Function.Injective φ) (p : Value φ z A x s)
    (h : x⁻¹ ∈ ringAt φ z A) (m : x ≠ 0) (i : s ≠ 0) :
    Value φ z A x⁻¹ s⁻¹ := by
  have q : φ (C s⁻¹) = (φ (C s))⁻¹ := map_inv₀ (φ.comp C) _
  have ne : φ (C s) ≠ 0 := (map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr i
  obtain ⟨w,k,g⟩ := p
  let R := ringAt φ z A
  refine ⟨_,R.mul_mem (R.mul_mem (R.neg_mem k) h)
    (fromUnits j (prime_X_sub_C (A.a*z)) C i),?_⟩
  rw [q]
  apply mul_right_cancel₀ (mul_ne_zero m ne)
  calc
    _ = -(x-φ (C s)) := by field_simp; ring
    _ = _ := by rw [g];field_simp

lemma Value.off (j : Function.Injective φ) (w : z ≠ 0) (e : A.a ≠ B.a) :
    Value φ z A (B.u φ z)⁻¹ ((A.a-B.a)*z)⁻¹ := by
  apply Value.inverse j _ (other j w e) (B.nz j z) (mul_ne_zero (sub_ne_zero.mpr e) w)
  rw [Ray.u,map_sub,sub_mul]
  exact (Value.position φ z A).sub (Value.scalar _ _ _ _)

lemma Value.zero [CharZero K] [CharZero E] (t : Parameter φ)
    (p : Value φ z A x s) (h : Multiple (ringAt φ z A) (A.u φ z) x) : s = 0 := by
  by_contra i
  have l := local_at t (prime_X_sub_C (A.a*z))
  apply l.impossible (x:=φ (C s)) _ (fromUnits t.inj _ C i)
    ((map_ne_zero_iff (φ.comp C) (φ.comp C).injective).mpr i)
  obtain ⟨u,j,g⟩ := h
  obtain ⟨v,k,f⟩ := p
  refine ⟨_,(ringAt φ z A).sub_mem j k,?_⟩
  unfold Ray.u at g f
  linear_combination g-f

end
end Three.LineCompare
