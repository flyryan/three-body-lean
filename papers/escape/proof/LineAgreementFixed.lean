import LineAgreementOrigin

/-! Every weighted pole difference is constant in the second coordinate -/
namespace Three.LineAgreement
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k x d : K} {N : ℕ} {c : ℕ → E} {A B F : Ray K} {S : Subring K}


omit [CharZero K] in
lemma fixed_pair (w : Law δ) (a : A.Fixed δ) (e : B.Fixed δ) (i : A.a ≠ B.a) :
    δ (pair A B) = 0 := by
  rw [pair,div_eq_mul_inv,prodD w,prodD w,w.add,LineResidue.inv w (sub_ne_zero.mpr i),
    w.sub,a.da,e.da,e.dr]
  ring

omit [CharZero K] in
lemma fixed_total (w : Law δ) (g : LineTriple.Good δ z b A B F) : δ (total A B F) = 0 := by
  rw [total,w.add,fixed_pair w g.left g.mid g.lm,fixed_pair w g.left g.right g.rl.symm,add_zero]

end
end Three.LineAgreement
