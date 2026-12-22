import TurnShapeMetric

/-! The two shape equations and the independent energy identity. -/
namespace Three.TurnShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type*} [Field E] {F D : E → E} {x y u v d α β γ P Q e T S R w b J s : E}


variable (m : State F x y u v d α β γ P Q)
include m

set_option maxHeartbeats 800000 in
theorem link [CharZero E] :
    rate α γ (area x y u v)*
      metric γ (d/x) (sizeRate (clock F x (y/x) (area x y u v) (d/x) γ) (d/x) x⁻¹) =
      (d/x)^4*(2*γ*((TurnMotion.energy x y u v d α β P Q/α)/(x⁻¹)^2+
        (1+β/α/(d/x))/x⁻¹)-cost γ (P/α) (γ^2*Q/α) (d/x)) := by
  rw [TurnMotion.energy,potential,charges m,rate]
  have a:=metric_value m
  rw [show γ*area x y u v^2/α*
      metric γ (d/x) (sizeRate (clock F x (y/x) (area x y u v) (d/x) γ) (d/x) x⁻¹)=
      γ/α*(area x y u v^2*(x⁻¹)^2*
        metric γ (d/x) (sizeRate (clock F x (y/x) (area x y u v) (d/x) γ) (d/x) x⁻¹))/(x⁻¹)^2 by
      field_simp [m.nx],←a]
  field_simp [m.nx,m.g,m.a,m.nd]
  ring

theorem equations [CharZero E] :
    System (clock F x (y/x) (area x y u v) (d/x) γ) (d/x) x⁻¹
      (rate α γ (area x y u v)) (β/α) γ (P/α) (γ^2*Q/α)
      (TurnMotion.energy x y u v d α β P Q/α) := by
  have h:=IsoRatio.clock_law (x:=x) (s:=y/x) (J:=area x y u v) (R:=d/x) (γ:=γ) m.law
  have n:=div_ne_zero m.nd m.nx
  exact ⟨h,step m,n,inv_ne_zero m.nx,nonzero m,
    div_ne_zero (mul_ne_zero m.g (pow_ne_zero 2 m.moving)) m.a,speed m,
    radial h (by rw [clock,m.ax,mul_zero]) (step m) n m.a (square m) (left m) (accelerate m),
    link m⟩

end
end Three.TurnShape
