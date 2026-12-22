import TurnGaloisFinal

/-! Recover the companion from the energy on the nondegenerate chart. -/
namespace Three.TurnSize
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}


def recover (D : E → E) (R w e γ T S h : E) :=
  R^4*(2*γ*(h/w^2+(1+e/R)/w)-cost γ T S R) / metric γ R (sizeRate D R w)

omit [CharZero E] in
theorem solve {e γ T S h : E} (m : TurnShape.System D R w β e γ T S h)
    (n : metric γ R (sizeRate D R w)≠0) : recover D R w e γ T S h=β := by
  rw [recover,←m.energy,mul_div_cancel_right₀ _ n]

omit [CharZero E] in
theorem recover_map {L : Type*} [Field L] {U : L → L} {e γ T S h : E}
    (g : E →+* L) (c : ∀ x, g (D x)=U (g x)) :
    g (recover D R w e γ T S h)=recover U (g R) (g w) (g e) (g γ) (g T) (g S) (g h) := by
  simp only [recover,metric,cost,sizeRate,N,map_mul,map_add,map_sub,map_pow,
    map_div₀,map_one,map_ofNat,c]

end
end Three.TurnSize
