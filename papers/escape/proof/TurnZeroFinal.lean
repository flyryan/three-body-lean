import TurnZeroPole

/-! A version of the torque equation valid before determining the pole order. -/
namespace Three.TurnZero
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnAway
variable (v : Near P D z w b e γ T S h)
include v


omit [CharZero K] in
theorem weak_turn :
    U z w*(spin (P.i T) (P.i S) z + z*(logD D z (z*B z b)+3*(z*B z b))/2)=z^3-8 := by
  rw [prodD v.data.law,v.data.hz]
  convert turn v using 1
  ring

end
end Three.TurnZero
