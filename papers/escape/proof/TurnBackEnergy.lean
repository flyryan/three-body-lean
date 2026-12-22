import TurnBackMotion

/-! Reverse the energy without cancelling its kinetic factor. -/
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


omit [CharZero K] [CharZero E] in
lemma inertia :
    mass R⁻¹ γ qz = metric γ R (sizeRate D R w)/R^4 := by
  rw [mass,norm s.nr,metric,sizeRate,ratio,reverse s.nr,N]
  field_simp [s.nr,s.nw]
  ring

omit [CharZero K] [CharZero E] in
lemma energy :
    R⁻¹^2*b*mass R⁻¹ γ qz=R⁻¹^2*pay R⁻¹ e γ T S h w := by
  rw [inertia s,mul_assoc,←mul_div_assoc,s.energy,mul_div_cancel_left₀ _
    (pow_ne_zero 4 s.nr),cost,pay,norm s.nr]
  field_simp [s.nr,s.nn,s.nw]
  ring

end
end Three.TurnBack
