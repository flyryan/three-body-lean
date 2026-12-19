module

public import Tilt.Acceleration

/-! Eliminate angular velocities. The formulas preceding the change of time
are valid even when m = 0. -/
@[expose] public section
noncomputable section
namespace Tilt
variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {m l o k X Y z a b c : F}

namespace Rates
variable (r : Rates D m l o k X Y z)
include r

omit [IsStrictOrderedRing F] in
theorem omega : o = m/Y^2 := (eq_div_iff (pow_ne_zero _ r.yp.ne')).mpr r.om.symm
omit [IsStrictOrderedRing F] in
theorem kappa : k = l/Y^2 := (eq_div_iff (pow_ne_zero _ r.yp.ne')).mpr r.kl.symm

theorem turn : z = m*X/(2*Y^3) := by
  have := r.yp
  rw [r.dz,r.omega]
  field_simp

omit [IsStrictOrderedRing F] in
theorem omega_d : D o = -2*m*D Y/Y^3 := by
  have := r.yp
  rw [r.omega,D.leibniz_div,r.dm,D.leibniz_pow]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem turn_d : D z = m*D X/(2*Y^3)-3*m*X*D Y/(2*Y^4) := by
  have := r.yp
  have v : D 2 = 0 := by rw [show (2:F)=1+1 by ring,map_add,D.map_one_eq_zero,add_zero]
  rw [r.turn,D.leibniz_div,D.leibniz,D.leibniz,r.dm,v,D.leibniz_pow]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub]
  field_simp
  ring

end Rates

namespace Dynamics
variable (d : Dynamics D m l o k X Y z a b c)
include d

theorem ddx : D (D X) = m^2*X^3/(4*Y^6) + X*a/Y^3 := by
  have := d.yp
  rw [sub_eq_iff_eq_add.mp d.horizontal,d.toRates.turn]
  field_simp
  ring

theorem ddy : D (D Y) = (m^2+l^2)/Y^3 - 3*m^2*X^2/(4*Y^5) + b/Y^2 := by
  have := d.yp
  have h := d.vertical
  rw [d.toRates.turn,d.toRates.omega,d.toRates.kappa] at h
  field_simp at h ⊢
  linear_combination h

theorem speed : 3*m*(Y*D X-X*D Y) = 2*Y*c := by
  have := d.yp
  have h := d.mixed
  rw [d.toRates.turn_d,d.toRates.omega_d,d.toRates.turn,d.toRates.omega] at h
  field_simp at h
  linear_combination h

end Dynamics
end Tilt
