import TurnTraceConstant

/-! The constant parts agree and the positive-degree readings vanish. -/
namespace Three.TurnTrace
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal TurnFinite TurnFlat
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {f : K}


omit [CharZero K] [CharZero E] in
theorem compare [IsAlgClosed K] (m : Param P.i R j) (n : R≠0)
    (p : Value P R 0) (t : Fifth P R x a b c d) (o : Off P.i R x)
    (y : x∈j.fieldRange) (k : P₁.i=P.i) (z₁ : Value P₁ R⁻¹ 0)
    (g : Value P₁ (x-P₁.i u/R⁻¹) v) : c=v ∧ d=0 := by
  obtain ⟨e,f⟩:=constant m n p t o y k z₁ g
  subst v
  obtain ⟨l,r⟩:=reading n t u
  rw [e,sub_self] at r
  have l₀:=r.mul p
  rw [mul_zero,show (0-P.i l*R)/R^2*R= -P.i l by field_simp;ring] at l₀
  have q : l=0:=neg_eq_zero.mp (((P.const l).neg).unique l₀)
  rw [q,map_zero,zero_mul,sub_zero,zero_div] at r
  exact ⟨rfl,r.unique P.zero⟩

omit [CharZero K] [CharZero E] in
theorem simple [IsAlgClosed K] (m : Param P.i R j) (n : R≠0)
    (p : Value P R 0) (t : Fifth P R x a b c d) (o : Off P.i R x)
    (y : x∈j.fieldRange) (k : P₁.i=P.i) (z₁ : Data P₁ H R⁻¹)
    (g : Flat P₁ R⁻¹ x v) : b=0 := by
  have u : Value P₁ (x-P₁.i 0/R⁻¹) v := by simpa using g.value z₁
  obtain ⟨e,_⟩:=constant m n p t o y k z₁.vanish u
  rw [reduced,map_zero,zero_mul,sub_zero,← k] at e
  have f : Value P₁ ((x-P₁.i v)/R⁻¹) b := by
    have r:=((P₁.const a).mul (z₁.vanish.pow 2)).add (P₁.const b)
    simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add] at r
    convert r using 1
    rw [←e]
    field_simp
    ring
  exact f.unique (g.first z₁)

end
end Three.TurnTrace
