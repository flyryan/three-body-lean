import TurnModelCubic

/-! Compare the differential and polynomial readings of the cubic coefficient. -/
namespace Three.TurnModel
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnLocal TurnEnd TurnJet
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {p : E} {C : K}


theorem cubic (g : Data P H R) (y : Log P H R p a b) (u : TurnJet.Jet P R p a b c) : c=a/8 := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have five : Value P 5 (5:K):=by simpa using P.nat 5
  have k:=(two.mul (u.deriv g).endval).sub (five.mul u.endval)
  have d : Value P ((2*H p-5*(p-P.i a)+P.i b*R^2)/R^3) c:=by
    simp only [map_zero,map_mul,map_ofNat] at k
    convert k using 1 <;> ring
  exact d.unique y.cubic

theorem determine [IsAlgClosed K] (s : Param P.i R j) (k : p∈j.fieldRange)
    (t : Off P.i R (TurnFinite.clear R p)) (g : Data P H R) (y : Log P H R p a b)
    (e : P₁.i=P.i) (v : Value P₁ R⁻¹ 0) (r : Rate P₁ R⁻¹ p l) :
    TurnFinite.clear R p=model P.i R a b l := by
  obtain ⟨c,h⟩:=linear s k t g y e v r
  have l₀:=cubic g y (read g h)
  have n : c=0:=by linear_combination 8*l₀
  rwa [n,map_zero,zero_mul,add_zero] at h

end
end Three.TurnModel
