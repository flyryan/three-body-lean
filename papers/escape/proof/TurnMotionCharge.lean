import TurnMotionEnergy

/-! One angular momentum contributes the correct signed term on the distance cover. -/
namespace Three.TurnMotion
noncomputable section
open ZPlane LinePole LogPole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F : E → E}
  {x y u v d α β γ P Q I k j T σ B : E}


theorem signed (w : Spin P Q σ B) (a : IsoConic.Cover I k j x y d T) :
    B/(down I x y)^2/(A k j T-σ)^2 = -(amount P Q x y)/4 := by
  rw [div_div,←mul_pow,mul_sub,←a.upper,up,down,amount]
  rcases w with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rw [show x+I*y-(x-I*y)*(-1)=2*x by ring,mul_pow]
    simp only [zero_div,add_zero]
    ring
  rw [show x+I*y-(x-I*y)*1=2*I*y by ring,mul_pow,mul_pow,a.sq]
  simp only [zero_div,zero_add]
  ring

theorem physical (m : Orbit F x y u v d α β γ P Q)
    (a : IsoConic.Cover I k j x y d T) (t : F I=0) :
    down I x y * (F (vel I u v) + A k j T * F (bar I u v)) =
      -potential α β x d+amount P Q x y := by
  rw [←contraction m,mul_add,←mul_assoc,←a.upper,vel,bar]
  unfold up down
  rw [quotient m.law (by norm_num : (2:E)≠0),quotient m.law (by norm_num : (2:E)≠0),
    m.law.add,m.law.sub,prodD m.law I v,t,LineWall.digit m.law]
  linear_combination -y*F v*a.sq

theorem kinetic (m : I^2= -1) (u v : E) :
    vel I u v*bar I u v=(u^2+v^2)/4 := by
  rw [vel,bar,div_mul_div_comm,product m]
  ring

end
end Three.TurnMotion
