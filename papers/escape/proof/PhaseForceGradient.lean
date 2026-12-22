import PhaseForceMetric

/-! A variation fixing the time constants reads the gradient of the kinetic energy. -/
namespace Three.PhaseForce
noncomputable section
open ZPlane LogPole LinePole IsoRatio TurnMotion TurnShape PhaseBase
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ}
  {F D W : E → E} {x y u v d α β γ P Q R w b T S h : E}
  {I z a r : E}


variable (m : Orbit F x y u v d α β γ P Q) (l : Law D) (k : ∀ a,F a=0 → D a=0)
include m l k

theorem length : d*D d=x*D x+γ*y*D y := by
  have e:=congrArg D m.dist
  rw [powerD l,l.add,powerD l,prodD l γ,k _ m.gx,powerD l] at e
  norm_num at e
  linear_combination e/2

theorem potential_rate :
    D (potential α β x d)= -α*D x/x^2-β*(x*D x+γ*y*D y)/d^3 := by
  rw [potential,l.add,quotient l m.nx,quotient l m.nd,k _ m.ax,k _ m.bx,←length m l k]
  field_simp [m.nx,m.nd]
  ring

theorem centrifugal_rate :
    D (amount P Q x y)= -2*(P*D x/x^3+Q*D y/y^3) := by
  rw [amount,l.add,quotient l (pow_ne_zero 2 m.nx),quotient l (pow_ne_zero 2 m.ny),
    k _ m.px,k _ m.qx,powerD l,powerD l]
  norm_num
  field_simp [m.nx,m.ny]
  ring

theorem gradient : D (u^2+v^2) = 2*(F u*D x+F v*D y) := by
  have h:=k _ (conserved m)
  rw [energy,l.sub,quotient l (by norm_num : (2:E)≠0),LineWall.digit l,l.add,
    potential_rate m l k,centrifugal_rate m l k] at h
  rw [m.first,m.second]
  linear_combination 2*h

end
end Three.PhaseForce
