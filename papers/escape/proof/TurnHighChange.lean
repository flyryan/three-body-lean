import TurnSimpleFinal

/-! Chart for a possible pole of order at least four. -/
namespace Three.TurnHigh
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b z x y : E} {q m : ℚ}
  {e γ T S h r a c : K}
open TurnBack TurnLimit
variable (v : Remote P H z w b e γ T S h)
local notation "pt" => ratio H w
local notation "iv" => (z^4*w)⁻¹
local notation "bt" => b/z^4
include v


def influx (z S V : E) := grav z*V+S/(band z)^2

def source (z e γ S h V : E) :=
  2*γ*z^2*(h*z^4*V^2+(1+e*z)*V)-S/band z

omit [CharZero K] [CharZero E] in
theorem drive_four (t : T=0) :
    drive z (P.i T) (P.i S) w/z^4=influx z (P.i S) iv := by
  rw [drive,spinBack,t,map_zero,influx]
  field_simp [v.data.nz,v.nn,v.nw]
  ring

omit [CharZero K] [CharZero E] in
theorem speed (t : T=0) :
    H bt+2*bt = -2*influx z (P.i S) iv := by
  rw [LineTame.split v.data.nz v.data.law v.data.hz,←drive_four v t]
  push_cast
  field_simp [v.data.nz]
  linear_combination v.speed

omit [CharZero K] [CharZero E] in
theorem radial (t : T=0) :
    bt*row H z pt=band z*pt*influx z (P.i S) iv+(1+P.i e*z^3)*iv := by
  rw [←drive_four v t]
  have u:=v.radial
  rw [pullBack,t,map_zero,sub_zero] at u
  rw [t,map_zero]
  field_simp [v.data.nz,v.nw]
  field_simp [v.nw] at u
  linear_combination u

end
end Three.TurnHigh
