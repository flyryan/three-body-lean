import LinePolynomialInfinity

/-! Quadratic polynomial descent and identification of the leading coefficient. -/
namespace Three.LinePolynomial
noncomputable section
open Polynomial LineValue LineChart LineBranch
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {s x : E}
  {i : K →+* E} {j : FieldOf K →+* E} {p : K[X]}


theorem Param.quadratic [IsAlgClosed K] (m : Param i s j) (n : s≠0) (e : P.i=i)
    (v : Value P s⁻¹ 0) (r : x∈j.fieldRange) (h : FiniteAt i s x) (b : s⁻¹^2*x ∈ P.S) :
    ∃ A B C : K, x=i A*s^2+i B*s+i C := by
  subst i
  obtain ⟨p,rfl⟩ := m.polynomial r h
  have a : s⁻¹*polyMap j p.divX ∈ P.S := by
    rw [m.peel n p,←mul_assoc,←sq,mul_sub]
    exact P.S.sub_mem b (P.S.mul_mem (P.S.pow_mem v.reg _) (P.constant _))
  obtain ⟨A,B,t⟩ := m.linear n v a
  exact ⟨A,B,p.coeff 0,by rw [m.step p,t];ring⟩

theorem Param.leading [IsAlgClosed K] (m : Param i s j) (n : s≠0) (e : P.i=i)
    (v : Value P s⁻¹ 0) (r : x∈j.fieldRange) (h : FiniteAt i s x)
    {A : K} (b : Value P (s⁻¹^2*x) A) :
    ∃ B C : K, x=i A*s^2+i B*s+i C := by
  obtain ⟨D,B,C,g⟩ := m.quadratic n e v r h b.reg
  subst i
  have l : Value P (s⁻¹^2*x) D := by
    have a := ((P.const D).add ((P.const B).mul v)).add ((P.const C).mul (v.pow 2))
    rw [show s⁻¹^2*x=P.i D+P.i B*s⁻¹+P.i C*s⁻¹^2 by rw [g]; field_simp]
    simpa using a
  exact ⟨B,C,(l.unique b) ▸ g⟩

end
end Three.LinePolynomial
