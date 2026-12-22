import ExitSeriesSmall

/-! An algebraic derivative cannot have a nonzero first inverse-time coefficient. -/
namespace Three.ExitSeries
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


theorem obstruction [CharZero K] [CharZero E] (l : Law D) (t : D s=1)
    (m : ∀ k,D (P.i k)=0) (n : s≠0)
    (p : Data P (logD (reverseD D s) s⁻¹) s⁻¹) (f : Term P s (D x) a b) :
    b=0 := by
  let H:=logD (reverseD D s) s⁻¹
  have z : H (P.i a*s-x)=s*(D x-P.i a) := by
    dsimp [H,logD,reverseD]
    rw [l.sub,prodD l,m,t]
    field_simp
    ring
  have u:=f.next
  rw [←z] at u
  exact u.unique (p.quiet.small _ (p.detect u.reg))

end
end Three.ExitSeries
