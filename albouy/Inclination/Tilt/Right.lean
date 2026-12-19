module

public import Tilt.Intermediate

/-! At a right angle the lengths vary in shape, while the normalized
coordinate frame on the labels is constant. -/
@[expose] public section
noncomputable section
namespace Tilt
variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {R l o k X Y z : F} {i j h : Edge F}

def Edge.fraction (i : Edge F) := i.A^2/i.d^2

namespace Side
variable (s : Side D R 0 i)
include s

omit [IsStrictOrderedRing F] in
theorem left_zero : D i.A = 0 := by rw [s.dA,zero_mul]
omit [IsStrictOrderedRing F] in
theorem right_zero : D i.B = 0 := by rw [s.dB,neg_zero,zero_mul]

theorem length_d : D i.d = D R*i.A^2/(2*i.d) := by
  have g := congrArg D s.sq
  simp only [D.leibniz_pow,D.leibniz,map_add,nsmul_eq_mul,smul_eq_mul,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,s.left_zero,s.right_zero] at g
  apply (eq_div_iff (mul_ne_zero (by norm_num) s.length.ne')).mpr
  linear_combination g

theorem stationary (hc : Kills D ℝ) (hr : D R = 0) : D i.a = 0 ∧ D i.b = 0 := by
  simp only [Edge.a,Edge.b,Edge.weight,D.leibniz,D.leibniz_div,D.leibniz_pow,
    s.left_zero,s.right_zero,s.length_d,hr,map_neg,hc i.μ]
  simp

theorem aneg : i.a ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (lift_pos s.mass).le) (pow_pos s.length _).le) (sq_nonneg _)

theorem vanishes (ha : i.a = 0) : i.A = 0 := by
  have p : (algebraMap ℝ F) i.μ ≠ 0 := (lift_pos s.mass).ne'
  have n : i.weight ≠ 0 := div_ne_zero (neg_ne_zero.mpr p) (pow_ne_zero _ s.length.ne')
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ha).resolve_left n)

theorem fraction_d : D i.fraction = -D R*i.fraction^2 := by
  have := s.length
  simp only [Edge.fraction,D.leibniz_div,D.leibniz_pow,nsmul_eq_mul,
    smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,s.length_d,s.left_zero]
  field_simp
  ring

theorem cross_d (hc : Kills D ℝ) :
    D i.c = -3/2*D R*(i.fraction*i.c) := by
  have := s.length
  simp only [Edge.fraction,Edge.c,Edge.weight,D.leibniz,D.leibniz_div,D.leibniz_pow,
    nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,s.length_d,s.left_zero,
    s.right_zero,map_neg,hc i.μ]
  field_simp
  ring

end Side

theorem Picture.negative (p : Picture D R 0 i j h) : i.a+j.a+h.a ≠ 0 := by
  intro e
  have u := p.first.aneg
  have v := p.second.aneg
  have w := p.third.aneg
  obtain ⟨s,ns,t⟩ := p.left.det
  rw [p.first.vanishes (by linarith),p.second.vanishes (by linarith),zero_mul,
    mul_zero,sub_zero] at t
  exact ((map_ne_zero (algebraMap ℝ F)).mpr ns) t.symm

theorem Dynamics.varies (d : Dynamics D 0 l o k X Y 0
    (i.a+j.a+h.a) (i.b+j.b+h.b) (i.c+j.c+h.c))
    (p : Picture D ((X/Y)^2) 0 i j h) : D ((X/Y)^2) ≠ 0 := by
  intro g
  have x := d.xp
  have y := d.yp
  have hl := d.lp
  have r := constant_sq g
  have eq : D X = (X/Y)*D Y := by
    have q := congrArg D (div_mul_cancel₀ X y.ne')
    rwa [D.leibniz,r,smul_zero,add_zero,smul_eq_mul,eq_comm] at q
  have ee := congrArg D eq
  rw [d.ddx,D.leibniz,r,smul_zero,add_zero,smul_eq_mul,d.ddy] at ee
  have f : Y*(i.a+j.a+h.a-(i.b+j.b+h.b)) = l^2 := by
    field_simp at ee
    apply mul_left_cancel₀ (pow_ne_zero 2 y.ne')
    linear_combination ee/4
  have ne := right_ne_zero_of_mul (f ▸ (sq_pos_of_pos hl).ne')
  have v := congrArg D f
  obtain ⟨ai,bi⟩ := p.first.stationary d.constant g
  obtain ⟨aj,bj⟩ := p.second.stationary d.constant g
  obtain ⟨ah,bh⟩ := p.third.stationary d.constant g
  simp only [D.leibniz,D.leibniz_pow,smul_eq_mul,map_sub,map_add,ai,aj,ah,bi,bj,bh,d.dl,
    smul_zero,mul_zero,add_zero,zero_add,sub_zero] at v
  have yy := (mul_eq_zero.mp v).resolve_left ne
  rw [yy,mul_zero] at eq
  have a := d.ddx
  rw [eq,map_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div,zero_add] at a
  exact div_ne_zero (mul_ne_zero x.ne' p.negative) (pow_ne_zero _ y.ne') a.symm

end Tilt
