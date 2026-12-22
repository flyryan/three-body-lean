import LineAgreementFinal

/-! The slopes and weights of a real positive linear form in complex kinetic coordinates -/
namespace Three.LineNormals
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare ComplexConjugate
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b : K} {N : ℕ} {c : ℕ → E} {A B F : Ray ℂ} {S : Subring K} {x y : ℂ} {r s t : ℝ}


def ray (x : ℂ) (r : ℝ) : Ray ℂ := ⟨-x/conj x, ↑r/conj x⟩

def valid (A : Ray ℂ) : Prop :=
  A.a ≠ 0 ∧ A.r ≠ 0 ∧ conj A.a = A.a⁻¹ ∧ conj A.r = -(A.r/A.a)

lemma proper (i : x ≠ 0) (e : 0 < r) : valid (ray x r) := by
  have j : conj x ≠ 0 := by simpa using i
  have k : (r:ℂ) ≠ 0 := by exact_mod_cast e.ne'
  refine ⟨div_ne_zero (neg_ne_zero.mpr i) j,div_ne_zero k j,?_,?_⟩
  · change conj (-x/conj x) = (-x/conj x)⁻¹
    rw [map_div₀,map_neg,starRingEnd_self_apply,inv_div,div_neg,neg_div]
  change conj ((r:ℂ)/conj x) = -(((r:ℂ)/conj x)/(-x/conj x))
  rw [map_div₀,Complex.conj_ofReal,starRingEnd_self_apply]
  field_simp

def independent (x y : ℂ) := x * conj y ≠ y * conj x

lemma slope (d : independent x y) : (ray x r).a ≠ (ray y s).a := by
  have a : x ≠ 0 := fun e => d (by rw [e,map_zero,zero_mul,mul_zero])
  have b : y ≠ 0 := fun e => d (by rw [e,map_zero,zero_mul,mul_zero])
  have i : conj x ≠ 0 := by simpa using a
  have j : conj y ≠ 0 := by simpa using b
  intro e
  have f := (div_eq_div_iff i j).mp e
  apply d
  linear_combination -f

end
end Three.LineNormals
