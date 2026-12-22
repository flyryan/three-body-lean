import LineFieldInfinity

/-! A polynomial bounded at infinity is constant. Simple fractions vanish there. -/
namespace Three.LineField
noncomputable section
open ZPlane LinePole Locus Polynomial LogPole
variable {K E : Type*} [Field K] [Field E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p g : K[X]} {x y H : E} {b : K} {S : Subring E} {N : ℕ} {c : ℕ → E} {a : K}


theorem limit.scalar (φ : K[X] →+* E) (a : K) : limit φ (φ (C a)) a :=
  ⟨C a,1,one_ne_zero,by simp,by simp,by simp⟩

theorem limit.fraction (j : Function.Injective φ) (a b : K) :
    limit φ (φ (C a)/(φ X-φ (C b))) 0 := by
  refine ⟨C a,X-C b,X_sub_C_ne_zero _,?_,by simp,by simp⟩
  rw [←map_sub]
  exact div_mul_cancel₀ _ ((map_ne_zero_iff _ j).mpr (X_sub_C_ne_zero _))

theorem limit.unique (j : Function.Injective φ) (h : x ∈ φ.range) (l : limit φ x a) :
    x = φ (C a) := by
  obtain ⟨p,q,n,k,d,e⟩ := l
  obtain ⟨f,rfl⟩ := h
  rw [←map_mul] at k
  obtain rfl := j k
  have t : f.natDegree = 0 := by
    by_cases z : f = 0
    · simp [z]
    rw [natDegree_mul z n] at d
    omega
  have u := eq_C_of_natDegree_eq_zero t
  rw [u,coeff_C_mul,coeff_natDegree] at e
  rw [u,mul_right_cancel₀ (leadingCoeff_ne_zero.mpr n) e]

end
end Three.LineField
