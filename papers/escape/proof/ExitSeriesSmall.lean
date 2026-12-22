import ExitSeriesShift

/-! Inverse cubes and their products by a shifted clock are small at each branch. -/
namespace Three.ExitSeries
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


lemma Term.square (u : Term P s x 0 b) : Term P s (x^2) 0 0 := by
  simpa only [sq,zero_mul,mul_zero,add_zero] using u.mul u

lemma Term.drop (u : Term P s x a b) (l : Term P s y 0 0) :
    Term P s (x*y) 0 0 := by
  simpa only [mul_zero,add_zero] using u.mul l

lemma cube (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a)
    (d : a^2=1) : Term P s (r⁻¹^3) 0 0 := by
  have h:=inverse n q l d
  rw [show r⁻¹^3=r⁻¹*(r⁻¹)^2 by ring]
  exact h.drop h.square

lemma late [CharZero K] (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a)
    (d : a^2=1) (g : r^2=normSq s (P.i b) (P.i c)) :
    Term P s ((s+P.i b)*r⁻¹^3) 0 0 := by
  have u:=(shifted n q l d g).drop (inverse n q l d).square
  rw [div_eq_mul_inv,mul_assoc,←pow_succ'] at u
  exact u

end
end Three.ExitSeries
