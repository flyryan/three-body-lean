import TurnModelOrigin

/-! At infinity the remainder cannot have a quadratic part. -/
namespace Three.TurnModel
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnLocal TurnEnd TurnJet
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {p : E} {C : K}


omit [CharZero K] [CharZero E] in
theorem infinity (n : R≠0) (v : Value P R⁻¹ 0) (k : Rate P R⁻¹ p l) (a b : K) :
    Value P (R⁻¹^2 * gap P.i R p a b l) 0 := by
  have d:=rate_finite n v k
  unfold Rate at k
  have t : Value P 8 (8:K):=by simpa using P.nat 8
  have f:=k.add (((v.neg.sub (t.mul (v.pow 2))).add (t.mul (v.pow 4))).mul d)
  have j:=(f.sub ((t.mul (P.const a)).mul (v.pow 4))).sub
    ((t.mul ((P.const b).sub (P.const a))).mul (v.pow 2))
  convert j using 1
  · rw [gap,TurnFinite.clear,N,model]
    field_simp [n]
    ring
  · ring

omit [CharZero K] [CharZero E] in
theorem polynomial (s : Param i R j) (k : p∈j.fieldRange) (a b l : K) :
    gap i R p a b l∈j.fieldRange := by
  have t : R∈j.fieldRange:=⟨_,s.var⟩
  have n : (8:E)∈j.fieldRange:=by simp
  have c (x : K) : i x∈j.fieldRange:=⟨_,s.base x⟩
  have m : model i R a b l ∈j.fieldRange :=
    j.fieldRange.add_mem (j.fieldRange.add_mem (j.fieldRange.mul_mem n (c a))
      (j.fieldRange.mul_mem (j.fieldRange.mul_mem n (j.fieldRange.sub_mem (c b) (c a)))
        (j.fieldRange.pow_mem t 2))) (j.fieldRange.mul_mem (c l) (j.fieldRange.pow_mem t 5))
  exact j.fieldRange.div_mem (j.fieldRange.sub_mem (TurnFinite.rational s k) m) (j.fieldRange.pow_mem t 2)

end
end Three.TurnModel
