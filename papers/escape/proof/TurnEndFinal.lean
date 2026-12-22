import TurnEndReading

/-! The three possibilities in the original logarithmic derivative. -/
namespace Three.TurnEnd
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit TurnFlat
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


omit v in
theorem remote (u : Data P (logD (LineBranch.reverseD D R) R⁻¹) R⁻¹)
    (s : TurnShape.System D R w b (P.i e) (P.i γ) (P.i T) (P.i S) (P.i h))
    (axis : TurnAway.Axis T S) (ng : γ≠0) (ne : e+80≠0) :
    Cases P R⁻¹ (ratio (logD D R) w) w T := by
  have r:=classify (chart u s axis ng ne)
  rwa [ratio,TurnBack.reverse s.nr,neg_mul,neg_div,neg_neg] at r

end
end Three.TurnEnd
