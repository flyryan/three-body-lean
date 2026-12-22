import RadialExactTerms

/-! An exact derivative with the same two residues and only simple poles there. -/
namespace Three.RadialExact
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse RadialForm 
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {T z r x w w₁ w₂ h : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {P : LineValue.Point K E} {a b c d u v : K} {p : Expr} 

def simple (i : ℝ →+* E) (T z r A B : E) (p : Expr) :=
  read i T r p + (A/(r*(r+T)^2)+B/(2*r^3))/z

theorem reduce (l : Law D) (d : D T=1) (e : D z=1)
    (q : r^2=T^2+h) (u : D h=0) (n : r≠0) (g : r+T≠0) (f : z≠0)
    {A B C : E} {i₀ : ℝ →+* E} (b : D B=0) (c : D C=0)
    (y : D x=body i₀ T z r A B C p) :
    ∃ w, D w=simple i₀ T z r A B p := by
  have h₁ := radius l d q u n
  have h₂ := first l d h₁ n g
  have h₃ := second l d h₁ n g
  refine ⟨x-lift z (r+T)⁻¹ (-(r+T)⁻¹*r⁻¹) B C,?_⟩
  rw [l.sub,y,terms l e f h₂ h₃ b c,body,simple]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring
end
end Three.RadialExact
