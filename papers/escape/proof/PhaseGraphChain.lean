import PhaseTangentFinal

/-! A proposed value of the complex velocity and its partner define a derivative through the positions. -/
namespace Three.PhaseGraph
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase PhaseForce IsoConic PhaseCircle
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w T S h : E}
  {I z a r p q U V : E}


def travel (D W : E → E) (I p q : E) (a : E) :=
  (p+q)*D a+I*(q-p)*W a

variable (b : PhaseBase.Basis F x y u v D W)
include b

omit [CharZero E] in
theorem rule (I p q : E) : Law (travel D W I p q) :=
  (b.first.scale _).plus (b.second.scale _)

omit [CharZero E] in
theorem kills (I p q : E) (h : F a=0) : travel D W I p q a=0 := by
  rw [travel,b.cf _ h,b.cs _ h,mul_zero,mul_zero,zero_add]

omit [CharZero E] in
theorem at_x (I p q : E) : travel D W I p q x=p+q := by
  rw [travel,b.dx,b.wx,mul_one,mul_zero,add_zero]

omit [CharZero E] in
theorem at_y (I p q : E) : travel D W I p q y=I*(q-p) := by
  rw [travel,b.dy,b.wy,mul_one,mul_zero,zero_add]

omit b [CharZero E] in
theorem action (D W : E → E) (I p q : E) :
    p*travel D W I p q p=p*q*up I (D p) (W p)+down I (D p) (W p)*p^2 := by
  rw [travel,up,down]
  ring

end
end Three.PhaseGraph
