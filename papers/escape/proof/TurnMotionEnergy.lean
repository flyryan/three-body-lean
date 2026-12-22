import TurnMotionOrbit

/-! Energy conservation with both centrifugal terms. -/
namespace Three.TurnMotion
noncomputable section
open ZPlane LinePole LogPole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F : E → E}
  {x y u v d α β γ P Q I k j T σ B : E}


variable (m : Orbit F x y u v d α β γ P Q)
include m

theorem gravity : F (potential α β x d) = -α*u/x^2-β*(x*u+γ*y*v)/d^3 := by
  rw [potential,m.law.add,quotient m.law m.nx,quotient m.law m.nd,m.ax,m.bx,m.left,←distance m]
  field_simp [m.nx,m.nd]
  ring

theorem centrifugal : F (amount P Q x y)= -2*(P*u/x^3+Q*v/y^3) := by
  rw [amount,m.law.add,quotient m.law (pow_ne_zero 2 m.nx),quotient m.law (pow_ne_zero 2 m.ny),
    m.px,m.qx,powerD m.law,powerD m.law,m.left,m.right]
  norm_num
  field_simp [m.nx,m.ny]
  ring

theorem conserved : F (energy x y u v d α β P Q)=0 := by
  rw [energy,m.law.sub,quotient m.law (by norm_num : (2:E)≠0),LineWall.digit m.law,
    m.law.add,m.law.add,powerD m.law,powerD m.law,gravity m,centrifugal m,m.first,m.second]
  norm_num
  ring

theorem rates (t : F I=0) :
    F (up I x y) = 2*vel I u v ∧ F (down I x y) = 2*bar I u v := by
  unfold up vel bar down
  simp only [up,m.law.add,m.law.sub,prodD m.law,t,m.left,m.right]
  constructor <;> ring

end
end Three.TurnMotion
