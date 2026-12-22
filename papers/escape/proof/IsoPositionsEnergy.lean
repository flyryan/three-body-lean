import IsoRatioFinal

/-! Conservation in the reduced field from the accelerations alone. -/
namespace Three.IsoPositions
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} {W : E → E}


def potential (α r x R : E) := α/x+α*r/(x*R)
def energy (α r x R u v : E) := (u^2+v^2)/2-potential α r x R

variable (m : Motion c e F x y u v R α γ)
include m

theorem distance : (x*R)^2=x^2+γ*y^2 := by
  have h := m.shape
  rw [div_pow] at h
  have a := congrArg (fun t => x^2*t) h
  rw [mul_left_comm,mul_comm _ (y^2 / x^2)] at a
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 m.nx)] at a
  linear_combination a

variable [CharZero E]

theorem distance_rate : x*R*F (x*R) = x*u + γ*y*v := by
  have h := congrArg F (distance m)
  rw [powerD m.law,m.law.add,powerD m.law,m.left,prodD m.law γ (y^2),m.gm,powerD m.law,m.right] at h
  norm_num at h
  linear_combination h/2

theorem gravity_work :
    F (potential α (c e) x R) = u*F u+v*F v := by
  have a := (eq_div_iff (pow_ne_zero 2 m.nx)).mpr ((mul_comm _ _).trans m.first)
  have b := (eq_div_iff (pow_ne_zero 2 m.nx)).mpr ((mul_comm _ _).trans m.second)
  have r := (eq_div_iff (mul_ne_zero m.nx m.nr)).mpr ((mul_comm _ _).trans (distance_rate m))
  rw [potential,m.law.add,quotient m.law m.nx,m.ax,m.left,
    quotient m.law (mul_ne_zero m.nx m.nr),prodD m.law,m.fixed,m.ax,r,a,b,radial]
  field_simp [m.nx,m.nr]
  ring

theorem conserved : F (energy α (c e) x R u v) = 0 := by
  rw [energy,m.law.sub,quotient m.law (by norm_num : (2:E)≠0),
    LineWall.digit m.law,m.law.add,powerD m.law,powerD m.law,gravity_work m]
  norm_num
  ring

end
end Three.IsoPositions
