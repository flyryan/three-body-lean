import TurnTotalFinal

/-! The inverse size has no full pole at a finite nonzero point. -/
namespace Three.TurnFinite
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial TurnSum
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E}


def clear (R x : E) := (R^3-8)*N R*x

variable (s : TurnAway.Here P D z R w β e γ T S h r)
include s

theorem slight : Value P (z*w) 0 := by
  by_cases a : N r=0
  · exact TurnSides.vanishes s a
  exact small_product s.data.vanish (TurnAway.regular s a)

omit s [CharZero K] [CharZero E] in
theorem change_rate (D : E→E) (z R w : E) :
    z*ratio (logD D R) w=R*ratio (logD D z) w := by
  rw [ratio,ratio,logD,logD]
  ring

theorem root (a : r^3=8) :
    ∃ q : ℚ, 0≤q ∧ Value P (clear R (ratio (logD D R) w)) (24*N r*(q:K)) := by
  have g : N r≠0:=by
    intro k
    have y : r^2=1:=sub_eq_zero.mp k
    have l : r=8:=by rw [←a,show r^3=r*r^2 by ring,y,mul_one]
    norm_num [l] at y
  obtain ⟨q,n,c,_⟩:=s.data.finite (TurnAway.regular s g) s.state.nw
  have v:=TurnAway.value s
  have x:=P.const r
  have f:=((((v.pow 2).add (x.mul v)).add (x.pow 2)).mul (TurnAway.gap s)).mul (v.mul c)
  refine ⟨q,n,?_⟩
  convert f using 1
  · rw [←change_rate D z R w,s.atR,clear]
    have b : P.i r^3=8:=by rw [←map_pow,a,map_ofNat]
    linear_combination N R*ratio (logD D R) w*b
  · linear_combination -3*N r*(q:K)*a

end
end Three.TurnFinite
