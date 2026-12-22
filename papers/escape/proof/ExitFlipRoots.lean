import ExitPulseFinal

/-! A simple isolated zero precludes a square of a rational function. -/
namespace Three.ExitFlip
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


/-- The first monic quadratic has a simple zero where the second one does not vanish. -/
def SplitPair (a b c d : K) :=
  ∃ α : K,(α+a)^2+b=0 ∧ α+a≠0 ∧ (α+c)^2+d≠0

def sqLine (a b : K) : K[X] := (X+C a)^2+C b

lemma parity (u : SplitPair a b c d) {p q : K[X]} (h : IsRelPrime p q)
    (e : q^2*sqLine a b=p^2*sqLine c d) : False := by
  obtain ⟨α,l,n,r⟩:=u
  have z : eval α (sqLine a b)=0:=by simpa [sqLine] using l
  have w : eval α (sqLine c d)≠0:=by simpa [sqLine] using r
  have t:=congrArg (Polynomial.eval α) e
  simp only [eval_mul,eval_pow,z,mul_zero] at t
  have root : eval α p=0:=sq_eq_zero_iff.mp ((mul_eq_zero.mp t.symm).resolve_right w)
  have non : eval α q ≠ 0 := by
    intro d₀
    exact not_isUnit_X_sub_C α (h (dvd_iff_isRoot.mpr root) (dvd_iff_isRoot.mpr d₀))
  have dz : eval α (Polynomial.derivative (sqLine a b))≠0 := by
    simp [sqLine,derivative_pow,n]
  have v:=congrArg (fun x : K[X]=>eval α (Polynomial.derivative x)) e
  simp only [derivative_mul,derivative_pow,eval_add,eval_mul,eval_pow,z,mul_zero,root,
    zero_pow (by decide : 2≠0),show (2:ℕ)-1=1 by decide,pow_one,zero_mul,
    add_zero,zero_add] at v
  exact mul_ne_zero (pow_ne_zero 2 non) dz v

end
end Three.ExitFlip
