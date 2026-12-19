module

public import Tilt.Scalars

/-! When the two planes have a genuine intermediate inclination, normalize
the derivative by the (nonzero) rate of label rotation. -/
@[expose] public section
noncomputable section
namespace Tilt

variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F]
  {D : Derivation ℤ F F} {m l o k X Y z R a b c : F} {i : Edge F}

def changeRate (D : Derivation ℤ F F) (z : F) : Derivation ℤ F F := z⁻¹ • D
omit [LinearOrder F] [IsStrictOrderedRing F] [Algebra ℝ F] in
theorem changeRate_eq (t : F) : changeRate D z t = z⁻¹ * D t := rfl

omit [IsStrictOrderedRing F] in
theorem Side.changing (s : Side D R z i) (h : z ≠ 0) :
    Turning (changeRate D z) R i := by
  exact ⟨by rw [changeRate_eq,s.dA,inv_mul_cancel_left₀ h],
    by rw [changeRate_eq,s.dB,neg_mul,mul_neg,inv_mul_cancel_left₀ h],
    s.norm,s.pos,s.mass,s.length.ne',s.sq⟩

namespace Rates
variable (r : Rates D m l o k X Y z) (hm : m ≠ 0)
include r

theorem nonzero (hm : m ≠ 0) : z ≠ 0 := by
  rw [r.turn]
  exact div_ne_zero (mul_ne_zero hm r.xp.ne') (mul_ne_zero (by norm_num) (pow_ne_zero _ r.yp.ne'))

include hm

theorem shape_d : changeRate D z ((X/Y)^2) = 4*(Y*D X-X*D Y)/m := by
  have := r.yp
  have := r.xp
  rw [changeRate_eq,r.turn,D.leibniz_pow,D.leibniz_div]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

theorem shape_dd : changeRate D z (changeRate D z ((X/Y)^2)) =
    8*Y^3*(Y*D (D X)-X*D (D Y))/(m^2*X) := by
  have c : D 4 = 0 := by rw [show (4:F)=1+1+1+1 by ring]; simp [D.map_one_eq_zero]
  have := r.yp
  have := r.xp
  rw [r.shape_d hm,changeRate_eq,r.turn,D.leibniz_div,r.dm]
  simp only [D.leibniz,c,map_sub,smul_eq_mul]
  field_simp
  ring

theorem width_d : changeRate D z (m^2/Y) = -2*m*Y*D Y/X := by
  have := r.yp
  have := r.xp
  rw [changeRate_eq,r.turn,D.leibniz_div,D.leibniz_pow,r.dm,smul_zero,smul_zero]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem width_dd : changeRate D z (changeRate D z (m^2/Y)) =
    -4*Y^3*((D Y^2+Y*D (D Y))*X-Y*D Y*D X)/X^3 := by
  have c : D 2 = 0 := by rw [show (2:F)=1+1 by ring,map_add,D.map_one_eq_zero,add_zero]
  have := r.yp
  have := r.xp
  rw [r.width_d hm,changeRate_eq,r.turn,D.leibniz_div]
  simp only [D.leibniz,c,r.dm,map_neg,smul_eq_mul]
  field_simp
  ring

end Rates
end Tilt
