import TurnLimitFinal

/-! Equations for the product of the scaled speed and the size. -/
namespace Three.TurnProduct
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
include v


def supply (z T S w : E) := grav z-spinBack z T S*w

def lift (z e T w : E) := 1+e*z^3-T*w

omit [CharZero K] [CharZero E] in
theorem pull :
    drive z (P.i T) (P.i S) w*w=supply z (P.i T) (P.i S) w := by
  rw [drive,sub_mul,div_mul_cancel₀ _ v.nw,supply]

omit [CharZero K] [CharZero E] in
theorem speed :
    H (b*w)=(2+pt)*(b*w) - 2*supply z (P.i T) (P.i S) w := by
  rw [← pull v,prodD v.data.law,show H b=2*b + -2*drive z (P.i T) (P.i S) w by
    linear_combination v.speed,ratio]
  field_simp [v.nw]
  ring

omit [CharZero K] [CharZero E] in
theorem radial :
    b*w*row H z pt=band z*pt*supply z (P.i T) (P.i S) w+lift z (P.i e) (P.i T) w := by
  rw [← pull v,lift]
  have l:=congrArg (fun x=>x*w) v.radial
  rw [pullBack,sub_mul (a:=_/_),div_mul_cancel₀ _ v.nw] at l
  linear_combination l

end
end Three.TurnProduct
