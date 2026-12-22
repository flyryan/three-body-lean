import TurnCountFinal

/-! Subtract the principal part and the possible linear term at infinity. -/
namespace Three.TurnTrace
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnLocal TurnFinite TurnFlat
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {f : K}


def reduced (i : K →+* E) (R x : E) (a b u : K) :=
  x - i a / R^3 - i b / R - i u*R

omit [CharZero K] [CharZero E] in
theorem reading (n : R≠0) (t : Fifth P R x a b c d) (u : K) :
    ∃ f : K, Value P ((reduced P.i R x a b u-P.i c-P.i f*R)/R^2) d := by
  obtain ⟨l,h⟩:=t
  refine ⟨l-u,?_⟩
  convert h using 1
  rw [reduced,TurnZero.U,map_sub]
  field_simp
  ring

omit [CharZero K] [CharZero E] in
theorem value (n : R≠0) (z₀ : Value P R 0) (t : Fifth P R x a b c d) (u : K) :
    Value P (reduced P.i R x a b u) c := by
  obtain ⟨f,h⟩:=reading n t u
  have l:=((h.mul (z₀.pow 2)).add ((P.const f).mul z₀)).add (P.const c)
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 n),sub_add_cancel,sub_add_cancel] at l
  simpa using l

omit [CharZero K] [CharZero E] in
theorem back (n : R≠0) (p : Value P R⁻¹ 0) (g : Value P (x-P.i u/R⁻¹) v) (a b : K) :
    Value P (reduced P.i R x a b u) v := by
  have k:=(g.sub ((P.const a).mul (p.pow 3))).sub ((P.const b).mul p)
  simp only [zero_pow (by decide : 3≠0),mul_zero,sub_zero] at k
  convert k using 1
  rw [reduced]
  field_simp
  ring

end
end Three.TurnTrace
