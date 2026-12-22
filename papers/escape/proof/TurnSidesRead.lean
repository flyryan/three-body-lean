import TurnSidesFace

/-! The two local multipliers when inverse size has a pole. -/
namespace Three.TurnSides
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Here P D z R w b e γ T S h r)
include v


theorem direction (j : N r=0) (g : Value P (ratio (logD D z) w) (q:K))
    (f : Value P (ratio (logD D z) b) (m:K))
    (k : Value P (z/b*TurnOrder.force R w (P.i e) (P.i T)) a) :
    2*((q:K)^2-q+q*(m:K)/2)+q=a := by
  have l:=(((gap_zero v j).mul (value v)).mul (TurnOrder.read v.data g f)).add g
  rw [side_eq v] at l
  have d:=l.unique k
  rw [mul_assoc 2 r r,←pow_two,show r^2=1 from sub_eq_zero.mp j,mul_one] at d
  exact d

omit [CharZero K] [CharZero E] in
theorem gravity_force (p : w∉P.S) :
    Value P (TurnOrder.force R w (P.i e) (P.i T)) (-(T*r^3)) := by
  have h:=((((value v).pow 3).add (P.const e)).mul (inverse_at_pole p)).sub
    ((P.const T).mul ((value v).pow 3))
  rw [TurnOrder.force,div_eq_mul_inv]
  simpa only [mul_zero,zero_sub] using h

omit [CharZero K] [CharZero E] in
theorem base_source (p : w∉P.S) (s : S=0) :
    Value P (logD D z b/z) (2*r*(-T)) := by
  have two : Value P 2 (2:K):=by simpa using P.nat 2
  have u:=(two.mul (value v)).mul (((gravity v).mul (inverse_at_pole p)).sub (P.const T))
  rw [mul_zero,zero_sub] at u
  rw [logD,mul_div_cancel_left₀ _ v.data.nz,v.state.speed,spin,s,map_zero,zero_div,
    sub_zero,div_eq_mul_inv]
  exact u

end
end Three.TurnSides
