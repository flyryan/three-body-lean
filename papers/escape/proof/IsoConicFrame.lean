import IsoNullFinal

/-! Algebraic kinetic coordinates. Neither positivity nor complex conjugation is required. -/
namespace Three.IsoConic
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] [CharZero E] {I k j x y u v R d T z α e : E}


def up (I x y : E) := x+I*y
def down (I x y : E) := x-I*y
def vel (I u v : E) := up I u v/2
def bar (I u v : E) := down I u v/2
def A (k j T : E) := IsoCover.read (IsoParameters.shift k j) (IsoParameters.scale k j) T
def eta (I k j α e : E) := -I*j*α*e/k

structure Frame (I k j : E) : Prop extends IsoParameters.Shape k j where
  sq : I^2= -1

omit [CharZero E] in
theorem Frame.ne (g : Frame I k j) : I≠0 := by
  intro h
  have m:=g.sq
  rw [h,zero_pow (by decide : 2≠0)] at m
  exact (neg_ne_zero.mpr one_ne_zero) m.symm

omit [CharZero E] in
theorem product (i : I^2= -1) (x y : E) : up I x y*down I x y = x^2+y^2 := by
  unfold up down
  linear_combination -y^2*i

omit [CharZero E] in
theorem nonzero (i : I^2= -1) (n : x^2+y^2≠0) : up I x y≠0 ∧ down I x y≠0 := by
  rw [←product i] at n
  exact ⟨left_ne_zero_of_mul n,right_ne_zero_of_mul n⟩

theorem speeds (i : I^2= -1) (n : u^2+v^2≠0) : vel I u v≠0 ∧ bar I u v≠0 :=
  ⟨div_ne_zero (nonzero i n).1 (by norm_num),div_ne_zero (nonzero i n).2 (by norm_num)⟩

omit [CharZero E] in
theorem crossed (I x y u v : E) :
    up I u v*down I x y-up I x y*down I u v = 2*I*area x y u v := by
  unfold up down area
  ring

theorem difference (i : I^2= -1) (g : area x y u v≠0)
    (n : x^2+y^2≠0) (m : u^2+v^2≠0) :
    vel I u v/bar I u v ≠ up I x y/down I x y := by
  intro w
  have b := (div_eq_div_iff (speeds i m).2 (nonzero i n).2).mp w
  have k : I≠0 := fun y => (neg_ne_zero.mpr one_ne_zero)
    (i.symm.trans (by rw [y];ring))
  apply mul_ne_zero (mul_ne_zero (by norm_num : (2:E)≠0) k) g
  rw [←crossed]
  unfold vel bar at b
  linear_combination 2*b

end
end Three.IsoConic
