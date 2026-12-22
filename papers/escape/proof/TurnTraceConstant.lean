import TurnTraceOrigin

/-! Compare the same rational residual at every finite place and at infinity. -/
namespace Three.TurnTrace
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal TurnFinite TurnFlat
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {f : K}


omit [CharZero K] [CharZero E] in
theorem finite (n : R≠0) (p : Value P R 0) (t : Fifth P R x a b c d)
    (o : Off P.i R x) (u : K) : FiniteAt P.i R (reduced P.i R x a b u) := by
  intro r
  by_cases m : r=0
  · subst r
    exact ⟨P,rfl,p,(value n p t u).reg⟩
  obtain ⟨Q,k,h,f⟩:=o r m
  refine ⟨Q,k,h,?_⟩
  rw [← k,reduced]
  have l:=(Q.const a).div (h.pow 3) (pow_ne_zero 3 m)
  exact Q.S.sub_mem (Q.S.sub_mem (Q.S.sub_mem f l.reg)
    ((Q.const b).div h m).reg) ((Q.const u).mul h).reg

omit [CharZero K] [CharZero E] in
theorem constant [IsAlgClosed K] (m : Param P.i R j) (n : R≠0)
    (p : Value P R 0) (t : Fifth P R x a b c d) (o : Off P.i R x)
    (y : x∈j.fieldRange) (k : P₁.i=P.i) (z₁ : Value P₁ R⁻¹ 0)
    (g : Value P₁ (x-P₁.i u/R⁻¹) v) :
    reduced P.i R x a b u=P.i v ∧ c=v := by
  have h : R∈j.fieldRange:=⟨_,m.var⟩
  have w (a : K) : P.i a∈j.fieldRange:=⟨_,m.base a⟩
  have r : reduced P.i R x a b u∈j.fieldRange:=
    j.fieldRange.sub_mem (j.fieldRange.sub_mem
      (j.fieldRange.sub_mem y (j.fieldRange.div_mem (w a) (j.fieldRange.pow_mem h 3)))
      (j.fieldRange.div_mem (w b) h)) (j.fieldRange.mul_mem (w u) h)
  obtain ⟨l,e⟩:=m.polynomial r (finite n p t o u)
  have f:=back n z₁ g a b
  rw [k,e] at f
  have j₁ : Param P₁.i R j:=k.symm ▸ m
  obtain ⟨q,d⟩:=j₁.constant n z₁ f.reg
  have s : v=q := by rw [d] at f;exact f.unique (P₁.const q)
  subst q
  rw [k] at d
  have r₀:=value n p t u
  rw [e,d] at r₀
  exact ⟨e.trans d,r₀.unique (P.const v)⟩

end
end Three.TurnTrace
