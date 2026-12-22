import RadialFormFinal

/-! The second derivative of the reciprocal of the sum with the signed radius. -/
namespace Three.RadialExact
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} 

lemma radius (l : Law D) (d : D T=1) (q : r^2=T^2+h)
    (u : D h=0) (n : r≠0) : D r=T/r := by
  have e:=congrArg D q
  rw [sq,sq,l.add,prodD l,prodD l,d,u] at e
  apply (eq_div_iff n).mpr
  apply mul_left_cancel₀ (two_ne_zero : (2:E)≠0)
  linear_combination e

omit [CharZero E] in
lemma first (l : Law D) (d : D T=1) (u : D r=T/r)
    (n : r≠0) (g : r+T≠0) :
    D (r+T)⁻¹ = -(r+T)⁻¹*r⁻¹ := by
  rw [LineResidue.inv l g,l.add,u,d]
  field_simp
  ring

omit [CharZero E] in
lemma second (l : Law D) (d : D T=1) (u : D r=T/r)
    (n : r≠0) (g : r+T≠0) :
    D (-(r+T)⁻¹*r⁻¹) = 1/r^3 := by
  rw [prodD l,l.neg,first l d u n g,LineResidue.inv l n,u]
  field_simp
end
end Three.RadialExact
