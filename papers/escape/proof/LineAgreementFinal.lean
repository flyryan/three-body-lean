import LineAgreementAntisymmetry

/-! All three constants agree, and any nonzero total weight forces them to vanish -/
namespace Three.LineAgreement
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k x d : K} {N : ℕ} {c : ℕ → E} {A B F : Ray K} {S : Subring K}


theorem equal (t : LineField.Chart φ D Z δ) (g : LineTriple.Good δ z b A B F)
    (o : Origin δ z S) (q : Recurrence D Z (LineTriple.force φ z b A B F) N c)
    (m : 0 < N) :
    total A B F = total B F A ∧ total B F A = total F A B := by
  obtain ⟨_,_,_,x,y,r⟩ := LineCompare.triple t g q m
  exact ⟨agree o g m x y,agree o g.next m y r⟩

theorem necessary (t : LineField.Chart φ D Z δ) (g : LineTriple.Good δ z b A B F)
    (o : Origin δ z S) (q : Recurrence D Z (LineTriple.force φ z b A B F) N c)
    (m : 0 < N) (e : A.r+B.r+F.r ≠ 0) : total A B F = 0 := by
  have u := equal t g o q m
  exact zero e u.1 u.2

end
end Three.LineAgreement
