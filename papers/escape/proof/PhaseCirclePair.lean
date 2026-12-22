import PhaseForceFinal

/-! Coordinates on the kinetic conic and their time derivatives. -/
namespace Three.PhaseCircle
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic LineChart PhaseField
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z p q r : E}


def size (u v : E) := (u^2+v^2)/4

omit [CharZero E] in
theorem pair (i : I^2= -1) (u v : E) : vel I u v*bar I u v=size u v := by
  rw [vel,bar,size,div_mul_div_comm,IsoConic.product i]
  norm_num

theorem first (I u v : E) : vel I u v+bar I u v=u := by
  rw [vel,bar,up,down]
  ring

theorem second (i : I^2= -1) (u v : E) : I*(bar I u v-vel I u v)=v := by
  rw [vel,bar,up,down]
  linear_combination -v*i

theorem flux (l : Law F) (k : F I=0) (u v : E) :
    F (vel I u v)=vel I (F u) (F v) := by
  rw [vel,vel,up,up,quotient l (by norm_num : (2:E)≠0),
    LineWall.digit l,l.add,prodD l,k]
  ring

theorem gradient (m : Orbit F x y u v d α β γ P Q) (l : Law D)
    (k : ∀ a,F a=0 → D a=0) :
    D (size u v)=(F u*D x+F v*D y)/2 := by
  rw [size,quotient l (by norm_num : (4:E)≠0),LineWall.digit l,PhaseForce.gradient m l k]
  ring

theorem track (b : PhaseBase.Basis F x y u v D W) (i : I^2= -1) (r : E) :
    vel I u v*F r=size u v*up I (D r) (W r)+down I (D r) (W r)*vel I u v^2 := by
  rw [b.chain,←pair i,up,down]
  linear_combination -(vel I u v*D r)*first I u v - (vel I u v*W r)*second i u v

end
end Three.PhaseCircle
