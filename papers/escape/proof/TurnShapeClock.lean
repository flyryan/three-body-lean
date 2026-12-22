import TurnShapeModel

/-! Shape as the independent variable. No pointwise assumption on either radial velocity. -/
namespace Three.TurnShape
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion
variable {E : Type*} [Field E] {F D : E → E} {x y u v d α β γ P Q e T S R w b J s : E}


def stretch (γ s J R : E) := γ*s*J/R

variable (m : State F x y u v d α β γ P Q)
include m

theorem nonzero : N (d/x)≠0 := by
  rw [shape m]
  exact mul_ne_zero m.g (pow_ne_zero _ (div_ne_zero m.ny m.nx))

theorem step [CharZero E] : clock F x (y/x) (area x y u v) (d/x) γ (d/x) = 1 := by
  rw [clock,distance_time m]
  field_simp [m.nx,m.ny,m.g,m.moving,m.nd]

theorem left :
    u= -stretch γ (y/x) (area x y u v) (d/x)*
      clock F x (y/x) (area x y u v) (d/x) γ x⁻¹ := by
  rw [clock,stretch,LineResidue.inv m.law m.nx,m.left]
  field_simp [m.nx,m.ny,m.g,m.moving,m.nd]

theorem right : v=(y/x)*u+area x y u v*x⁻¹ := by
  rw [area];field_simp [m.nx];ring

theorem square :
    stretch γ (y/x) (area x y u v) (d/x)^2*(d/x)^2=
      α*rate α γ (area x y u v)*N (d/x) := by
  rw [stretch,rate,shape m]
  field_simp [m.nx,m.nd,m.a]

theorem accelerate :
    stretch γ (y/x) (area x y u v) (d/x)*
      clock F x (y/x) (area x y u v) (d/x) γ u =
        α*(-1-(β/α)/(d/x)^3+P/α*x⁻¹) := by
  rw [stretch,clock,m.first]
  field_simp [m.a,m.g,m.moving,m.nd,m.nx,m.ny]

end
end Three.TurnShape
