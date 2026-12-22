import ExitSeriesRadius

/-! The shifted clock over its radius has zero first correction. -/
namespace Three.ExitSeries
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse
variable {K E : Type} [Field K] [Field E]
  {s x y z r u v w : E} {D H : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {P : LineValue.Point K E} {a b c d e f g h : K}


lemma shifted [CharZero K] (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a)
    (d : a^2=1) (g : r^2=normSq s (P.i b) (P.i c)) :
    Term P s ((s+P.i b)/r) a 0 := by
  have u:=shiftValue n q l d b
  refine ⟨u,?_⟩
  have h : a≠0 := by intro e;rw [e,sq,zero_mul] at d;exact zero_ne_one d
  have nr : r≠0 := (div_ne_zero_iff.mp (l.ne h)).1
  have w : a+a≠0 := by rw [←two_mul]; exact mul_ne_zero two_ne_zero h
  have t : ((s+P.i b)/r+P.i a)*(s*((s+P.i b)/r-P.i a))=s*(P.i (-c)/r^2) := by
    have a₀ : P.i a^2=1 := by rw [←map_pow,d,map_one]
    rw [map_neg]
    unfold normSq at g
    rw [show ∀ x y:E,(x+y)*(s*(x-y))=s*(x^2-y^2) by intros;ring,a₀,div_pow]
    congr 1
    rw [div_sub_one (pow_ne_zero 2 nr)]
    congr 1
    linear_combination -g
  simpa using (u.add (P.const a)).reduce w (reduce n q l d (-c)) t

lemma slack [CharZero K] (n : s≠0) (q : Value P s⁻¹ 0) (l : Value P (r/s) a)
    (d : a^2=1) (g : r^2=normSq s (P.i b) (P.i c)) :
    Term P s (1-(s+P.i b)/r) (1-a) 0 := by
  simpa only [sub_zero] using (one P s).sub (shifted n q l d g)

end
end Three.ExitSeries
