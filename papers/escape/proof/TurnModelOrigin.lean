import TurnFiniteFinal

/-! The model polynomial leaves a remainder of order greater than two at zero. -/
namespace Three.TurnModel
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnLocal TurnEnd TurnJet
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {p : E} {C : K}


def model (i : K →+* E) (R : E) (a b l : K) :=
  8*i a+8*(i b-i a)*R^2+i l*R^5

def gap (i : K →+* E) (R p : E) (a b l : K) :=
  (TurnFinite.clear R p-model i R a b l)/R^2

omit [CharZero K] [CharZero E] in
theorem origin (g : Data P H R) (k : Log P H R p a b) (l : K) :
    Value P (gap P.i R p a b l) 0 := by
  have r:=g.vanish
  have n : Value P 8 (8:K):=by simpa using P.nat 8
  have f:=((((r.pow 3).sub n).mul ((r.pow 2).sub P.one)).mul k.quad).add
    ((((r.pow 3).sub r).sub n).mul (P.const a))
  have j:=(f.sub (n.mul ((P.const b).sub (P.const a)))).sub ((P.const l).mul (r.pow 3))
  convert j using 1
  · rw [gap,TurnFinite.clear,N,model]
    field_simp [g.nz]
    ring
  · ring

omit [CharZero K] [CharZero E] in
theorem rate_finite (n : R≠0) (v : Value P R⁻¹ 0) (k : Rate P R⁻¹ p l) :
    Value P p l := by
  unfold Rate at k
  have d:=k.mul v
  rw [div_mul_cancel₀ _ (inv_ne_zero n),zero_mul] at d
  simpa using d.add (P.const l)

end
end Three.TurnModel
