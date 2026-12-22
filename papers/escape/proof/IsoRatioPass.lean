import IsoRatioClock

/-! Both first-order equations follow from the accelerations. -/
namespace Three.IsoRatio
noncomputable section
open ZPlane LogPole LinePole IsoEquation
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E}


variable (m : Motion c e F x y u v R α γ) (j : area x y u v ≠ 0)
include m j

theorem clock_speed :
    clock F x (y/x) (area x y u v) R γ (speed α (area x y u v) u) =
      R*tidal R*speed α (area x y u v) u/size α γ x (area x y u v) +
      R*radial (c e) R/(γ*(y/x)) := by
  have w := (eq_div_iff m.nx).mpr ((mul_comm _ _).trans (torque m))
  have a := (eq_div_iff (pow_ne_zero 2 m.nx)).mpr ((mul_comm _ _).trans m.first)
  have y₁ : y≠0 := fun h => nonzero m j (by rw [h,zero_div])
  rw [clock,speed,quotient m.law m.na,prodD m.law,m.ax,w,a,size]
  field_simp [m.nx,m.na,m.ng]
  ring

theorem size_ne : size α γ x (area x y u v) ≠ 0 :=
  div_ne_zero (mul_ne_zero m.ng (pow_ne_zero 2 j)) (mul_ne_zero m.na m.nx)

theorem physical [CharZero E] :
    Sol (clock F x (y/x) (area x y u v) R γ) R (size α γ x (area x y u v)) (c e) :=
  pair (clock_law m.law) (clock_step m j) m.nr m.shape m.ng (size_ne m j)
    (nonzero m j) (clock_ratio m j) (clock_speed m j) (clock_size m j)

end
end Three.IsoRatio
