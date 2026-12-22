import PhaseCircleFinal

/-! The angular part of the reduced acceleration has a distinct scaling degree. -/
namespace Three.PhaseTangent
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z r p q U V : E}


variable (m : Orbit F x y u v d α β γ P Q)
    (l : Law W) (k : ∀ a,F a=0 → W a=0) (a : W x=x) (b : W y=y)
include m l k a b

theorem length : W d=d := by
  apply mul_left_cancel₀ m.nd
  rw [PhaseForce.length m l k,a,b,←pow_two d,m.dist]
  ring

theorem first : W (F u)+2*F u= -P/x^3 := by
  rw [m.first,l.add,l.sub,quotient l (pow_ne_zero 2 m.nx),quotient l (pow_ne_zero 3 m.nd),
    quotient l (pow_ne_zero 3 m.nx),l.neg,prodD l,k _ m.ax,k _ m.bx,k _ m.px,
    powerD l,powerD l,powerD l,a,length m l k a b]
  norm_num
  field_simp [m.nx,m.nd]
  ring

theorem second : W (F v)+2*F v= -Q/y^3 := by
  rw [m.second,l.add,quotient l (pow_ne_zero 3 m.nd),quotient l (pow_ne_zero 3 m.ny),
    prodD l,prodD l,l.neg,k _ m.gx,k _ m.bx,k _ m.qx,
    powerD l,powerD l,b,length m l k a b]
  norm_num
  field_simp [m.ny,m.nd]
  ring

end
end Three.PhaseTangent
