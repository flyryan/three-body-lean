import IsoRatioMotion

/-! Using the shape parameter as the independent variable in the function field. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E}


def clock (F : E → E) (x s J R γ : E) (t : E) :=
  (x^2/J*R/(γ*s))*F t

theorem clock_law {s J : E} (l : Law F) : Law (clock F x s J R γ) := l.scale _

variable (m : Motion c e F x y u v R α γ) (j : area x y u v ≠ 0)
include m j

theorem nonzero : y/x ≠ 0 := by
  intro a
  have w:=ratio_time m
  rw [a,m.law.zero] at w
  exact div_ne_zero j (pow_ne_zero 2 m.nx) w.symm

theorem clock_ratio :
    clock F x (y/x) (area x y u v) R γ (y/x)=R/(γ*(y/x)) := by
  rw [clock,ratio_time m]
  field_simp [m.nx]

theorem clock_step [CharZero E] :
    clock F x (y/x) (area x y u v) R γ R=1 := by
  rw [clock,radius_time m]
  have a : y≠0 := fun h => nonzero m j (by rw [h,zero_div])
  field_simp [m.nx,m.nr,m.ng]

theorem clock_size :
    clock F x (y/x) (area x y u v) R γ (size α γ x (area x y u v)) =
      R*(2*tidal R-speed α (area x y u v) u/(y/x)) := by
  have w := (eq_div_iff m.nx).mpr ((mul_comm _ _).trans (torque m))
  rw [clock,size,quotient m.law (mul_ne_zero m.na m.nx),prodD m.law,m.gm,
    powerD m.law,w,prodD m.law,m.ax,m.left,speed]
  have a : y≠0 := fun h => nonzero m j (by rw [h,zero_div])
  norm_num
  field_simp [m.nx,m.na,m.ng]

end
end Three.IsoRatio
