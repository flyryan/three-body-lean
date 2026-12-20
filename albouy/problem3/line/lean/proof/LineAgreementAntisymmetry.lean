import LineAgreementSubtract

/-! A weighted sum of the three pole constants cancels exactly -/
namespace Three.LineAgreement
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k x d : K} {N : ℕ} {c : ℕ → E} {A B F : Ray K} {S : Subring K}


omit [CharZero K] in
lemma flip (A B : Ray K) : A.r*pair A B + B.r*pair B A = 0 := by
  rw [pair,pair,show B.a-A.a=-(A.a-B.a) by ring,div_neg]
  ring

omit [CharZero K] in
lemma antisymmetry (A B F : Ray K) :
    A.r*total A B F+B.r*total B F A+F.r*total F A B = 0 := by
  unfold total
  linear_combination flip A B + flip B F + flip F A

omit [CharZero K] in
lemma zero (s : A.r+B.r+F.r ≠ 0) (j : total A B F = total B F A)
    (h : total B F A = total F A B) : total A B F = 0 := by
  have k := antisymmetry A B F
  rw [←h,←j,←add_mul,←add_mul] at k
  exact (mul_eq_zero.mp k).resolve_left s

end
end Three.LineAgreement
