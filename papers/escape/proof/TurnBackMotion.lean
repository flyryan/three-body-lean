import TurnBackDifferential

/-! Derive both force equations in the reciprocal shape ratio. -/
namespace Three.TurnBack
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h : E}
open LineBranch
local notation "J" => logD (reverseD D R) R⁻¹
local notation "qz" => ratio (logD (reverseD D R) R⁻¹) w
variable (s : TurnShape.System D R w b e γ T S h)
include s


omit [CharZero K] in
lemma speed :
    J (R⁻¹^2*b)-2*(R⁻¹^2*b)= -2*drive R⁻¹ T S w := by
  rw [drives s,(IsoEquation.backward s.law s.step s.nr b).1]
  field_simp [s.nr]
  ring

omit [CharZero K] in
lemma radial :
    R⁻¹^2*b*row J R⁻¹ qz-band R⁻¹*qz*drive R⁻¹ T S w =
      pullBack R⁻¹ e T w := by
  rw [row,logarithm s,norm s.nr,drives s,pullBack,ratio,reverse s.nr]
  field_simp [s.nr,s.nw]
  linear_combination 2*s.radial

end
end Three.TurnBack
