import TurnAwayFinal

/-! At either axial shape, the distance gap has a simple zero. -/
namespace Three.TurnSides
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Here P D z R w b e γ T S h r)
include v


omit [CharZero K] [CharZero E] in
theorem gap_zero (g : N r=0) : Value P (N R/z) (2*r) := by
  have t:=value v
  have aq:=t.add (P.const r)
  rw [←two_mul] at aq
  have e : N R/z=R+P.i r:=by
    apply (div_eq_iff v.data.nz).mpr
    rw [v.atR,←sq_sub_sq,←map_pow,show r^2=1 from sub_eq_zero.mp g,map_one]
    rfl
  rw [e]
  exact aq

omit [CharZero K] in
theorem side_eq :
    N R/z * R * body (logD D z) (ratio (logD D z) w) (ratio (logD D z) b)
      +ratio (logD D z) w=z/b*TurnOrder.force R w (P.i e) (P.i T) := by
  apply mul_left_cancel₀ v.data.nz
  have a:=TurnOrder.finite v.data v.state
  rw [mul_add,←mul_assoc,←mul_assoc,mul_div_cancel₀ _ v.data.nz,a]
  ring

end
end Three.TurnSides
