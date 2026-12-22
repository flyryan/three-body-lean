import RadialExactSecond

/-! Discard an exact differential before testing the simple pole. -/
namespace Three.RadialExact
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} 

def lift (z w w₁ B C : E) :=
  B*((0-w*(z⁻¹)^2-w₁*z⁻¹)*(2:E)⁻¹)-C*((z⁻¹)^3*(3:E)⁻¹)

lemma third (l : Law D) : D (3:E)⁻¹=0 := by
  rw [LineResidue.inv l (by norm_num),show (3:E)=1+1+1 by norm_num,l.add,l.add,l.one]
  ring

lemma terms (l : Law D) (d : D z=1) (n : z≠0) (v : D w=w₁) (u : D w₁=w₂)
    {B C : E} (b : D B=0) (c : D C=0) :
    D (lift z w w₁ B C) = B*w/z^3 + C/z^4 - B*w₂/(2*z) := by
  rw [lift,l.sub,prodD l B,prodD l C,b,c,prodD l _ (2:E)⁻¹,prodD l _ (3:E)⁻¹,
    LineResidue.half l,third l,l.sub,l.sub,l.zero,prodD l w,prodD l w₁,powerD l,powerD l,
    LineResidue.inv l n,d,v,u]
  norm_num
  field_simp
  ring
end
end Three.RadialExact
