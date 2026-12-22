import TurnShapeClock

/-! The equation for the squared area rate. -/
namespace Three.TurnShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type*} [Field E] {F D : E → E} {x y u v d α β γ P Q e T S R w b J s : E}


variable (m : State F x y u v d α β γ P Q)
include m

set_option maxHeartbeats 800000 in
theorem torque :
    F (area x y u v)=α*(y/x)*(x⁻¹)^2*
      (pull (d/x)/x⁻¹-spin (P/α) (γ^2*Q/α) (d/x)) := by
  rw [area,m.law.sub,prodD m.law,prodD m.law,m.left,m.right,m.first,m.second,
    pull,spin,shape m]
  have a:=m.unit
  rw [div_mul_eq_mul_div,div_eq_iff m.a] at a
  field_simp [m.g,m.nx,m.nd,m.ny,m.a]
  ring_nf
  grind => ring

theorem speed [CharZero E] :
    clock F x (y/x) (area x y u v) (d/x) γ (rate α γ (area x y u v))=
      2*(d/x)*(pull (d/x)/x⁻¹-spin (P/α) (γ^2*Q/α) (d/x)) := by
  rw [clock,rate,quotient m.law m.a,prodD m.law,m.ax,m.gx,powerD m.law,torque m]
  norm_num
  field_simp [m.g,m.nx,m.ny,m.a,m.moving]

end
end Three.TurnShape
