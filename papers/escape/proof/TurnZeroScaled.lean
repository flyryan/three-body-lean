import TurnZeroFrame

/-! Transport and radial acceleration in the small-ratio chart. -/
namespace Three.TurnZero
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Near P D z w b e γ T S h)
include v


omit [CharZero K] [CharZero E] in
theorem first :
    logD D z (L z w b)=(1+ratio (logD D z) w)*L z w b+
      2*torque z (U z w) (spin (P.i T) (P.i S) z) := by
  rw [L,prodD v.data.law,prodD v.data.law,v.data.hz,←rate_at v,ratio]
  field_simp [v.state.nw]
  ring

omit [CharZero K] in
theorem second :
    L z w b*kinetic z (ratio (logD D z) w) (logD D z (ratio (logD D z) w))+
      N z*ratio (logD D z) w * torque z (U z w) (spin (P.i T) (P.i S) z)=
      z^5+P.i e*z^2-P.i T*z^2*U z w := by
  have t:=TurnOrder.finite v.data v.state
  have s : torque z (U z w) (spin (P.i T) (P.i S) z)=z*w*logD D z b/2 := by
    linear_combination -(rate_at v)/2
  rw [s,L,kinetic,U]
  rw [TurnOrder.body,TurnOrder.force,show ratio (logD D z) b=logD D z b/b from rfl] at t
  field_simp [v.state.nw,v.state.nb] at t
  linear_combination t/2

end
end Three.TurnZero
