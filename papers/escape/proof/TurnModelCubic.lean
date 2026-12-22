import TurnModelLinear

/-! Polynomiality recovers an honest cubic reading of the logarithmic sum. -/
namespace Three.TurnModel
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnFinite TurnLocal TurnEnd TurnJet
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {p : E} {C : K}


omit [CharZero K] [CharZero E] in
theorem weight (g : Data P H R) : TurnJet.Jet P R ((R^3-8)*N R) 8 (-8) (-1) := by
  have f:= (TurnJet.Jet.cube g).sub (TurnJet.Jet.const P R 8)
  have l:= (TurnJet.Jet.sq P R).sub (TurnJet.Jet.const P R 1)
  convert f.mul l g using 1 <;> simp [N,map_ofNat]

theorem read (g : Data P H R)
    (r : TurnFinite.clear R p=model P.i R a b l+P.i c*R^3) :
    TurnJet.Jet P R p a b ((c+a)/8) := by
  apply TurnJet.Jet.cancel _ (weight g) g (by norm_num)
  constructor
  rw [mul_comm p,←TurnFinite.clear,r,model]
  have j:=(P.const c).add ((P.const l).mul (g.vanish.pow 2))
  rw [zero_pow (by decide),mul_zero,add_zero] at j
  convert j using 1
  · simp only [map_add,map_mul,map_neg,map_ofNat]
    field_simp [g.nz]
    ring
  · ring

end
end Three.TurnModel
