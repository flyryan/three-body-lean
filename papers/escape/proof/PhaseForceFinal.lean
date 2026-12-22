import PhaseForceGradient

/-! Size, kinetic quadratic and reduced accelerations are position functions. -/
namespace Three.PhaseForce
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z a r : E}


variable (m : Orbit F x y u v d α β γ P Q)
include m

theorem dist_mem : d∈base F x y := by
  intro D l
  have h:=length m l.1 l.2.1
  rw [l.2.2.1,l.2.2.2,mul_zero,mul_zero,add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left m.nd

theorem sum_mem : u^2+v^2∈base F x y := by
  intro D l
  rw [gradient m l.1 l.2.1,l.2.2.1,l.2.2.2,mul_zero,mul_zero,add_zero,mul_zero]

theorem first_mem : F u∈base F x y := by
  let A:=base F x y
  have a:=PhaseBase.left F x y
  rw [m.first]
  exact A.add_mem (A.sub_mem (A.div_mem (A.neg_mem (constant x y m.ax)) (A.pow_mem a 2))
    (A.div_mem (A.mul_mem (constant x y m.bx) a) (A.pow_mem (dist_mem m) 3)))
    (A.div_mem (constant x y m.px) (A.pow_mem a 3))

theorem second_mem : F v∈base F x y := by
  let A:=base F x y
  have a:=PhaseBase.right F x y
  rw [m.second]
  exact A.add_mem (A.div_mem (A.mul_mem
    (A.mul_mem (A.neg_mem (constant x y m.bx)) (constant x y m.gx)) a)
    (A.pow_mem (dist_mem m) 3)) (A.div_mem (constant x y m.qx) (A.pow_mem a 3))

end
end Three.PhaseForce
