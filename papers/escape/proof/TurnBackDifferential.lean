import TurnBackChart

/-! Simplify both derivatives after reversal. -/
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
lemma drives :
    drive R⁻¹ T S w=D b/(2*R) := by
  rw [drive,grav,spinBack,norm s.nr,s.speed,spin,pull]
  field_simp [s.nr,s.nn,s.nw]

omit [CharZero K] [CharZero E] in
lemma logarithm : J qz+qz^2+qz=R^2*D (D w)/w := by
  have k : J (J w)=R*D w+R^2*D (D w) := by
    rw [reverse s.nr,reverse s.nr,prodD s.law,s.law.neg,s.step]
    ring
  have d : Law J:=logD_law (reverse_law s.law R) _
  rw [ratio,IsoRatio.quotient d s.nw,k,reverse s.nr]
  field_simp [s.nw]
  ring

end
end Three.TurnBack
