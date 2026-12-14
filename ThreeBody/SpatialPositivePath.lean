module

public import ThreeBody.SpatialPositiveFit

/-! # Recovering the three bodies and checking Newton's equations -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

variable (he : 0 ≤ M.energyOf X V₀)

/-- The physical solution, including the linear motion of the center of mass. -/
def position (M : Masses) (X V : Triple3) (T t : ℝ) :=
  shiftBy (M.center X + t • M.center V)
    ((radiusIn (M.energyOf X V) (strength M X) T t / √(M.spread X)) • centered M X)

def velocityAt (M : Masses) (X V : Triple3) (T t : ℝ) :=
  shiftBy (M.center V)
    ((speedIn (M.energyOf X V) (strength M X) T t / √(M.spread X)) • centered M X)

include he

lemma position_rate (hx : Sundman.ordinary X) (ht : t < T) :
    HasDerivAt (position M X V₀ T) (velocityAt M X V₀ T t) t :=
  (((radiusIn_deriv he (strength_pos M hx) ht).div_const _).smul_const _).add (line_deriv _ _ _)

lemma position_ordinary (hx : Sundman.ordinary X) (ht : t < T) :
    Sundman.ordinary (position M X V₀ T t) := by
  have ho := (shift_ordinary (M.center X) (centered M X)).mp (by rwa [restore])
  have hp := div_pos (radiusIn_pos he (strength_pos M hx) ht)
    (Real.sqrt_pos.mpr (Sundman.size_pos M hx))
  rw [position,shift_ordinary,ordinary_edges]
  rw [ordinary_edges] at ho
  simp only [Prod.smul_snd,Prod.smul_fst,← smul_sub]
  exact ⟨smul_ne_zero hp.ne' ho.1,smul_ne_zero hp.ne' ho.2.1,smul_ne_zero hp.ne' ho.2.2⟩

lemma energy_eq (hx : Sundman.ordinary X) (ht : t < T) :
    M.energyOf (position M X V₀ T t) (velocityAt M X V₀ T t) = M.energyOf X V₀ := by
  have hi := Sundman.size_pos M hx
  have hp := radiusIn_pos he (strength_pos M hx) ht
  have hr := div_pos (Real.sqrt_pos.mpr hi) hp
  have hb := Slice.scale_binding M (centered M X) hr
  rw [inv_div,RadialTime.centered_binding] at hb
  rw [position,velocityAt,shift_energy,Masses.energyOf,M.scale_spread,centered_spread,hb,
    div_pow,Real.sq_sqrt hi.le,div_mul_cancel₀ _ hi.ne']
  have ha := speedIn_energy he (strength_pos M hx) ht
  change _ = 2 * M.energyOf X V₀ * _ + 2*(M.binding X * √(M.spread X)) at ha
  field_simp
  linarith only [ha]

lemma velocity_rate (hx : Sundman.ordinary X) (ha : RadialTime.Aligned M X V₀)
    (ht : t < T) :
    HasDerivAt (velocityAt M X V₀ T) (M.accel (position M X V₀ T t)) t := by
  have hi := Sundman.size_pos M hx
  have hp := radiusIn_pos he (strength_pos M hx) ht
  have hr := div_pos (Real.sqrt_pos.mpr hi) hp
  have hb := Slice.scale_accel M (centered M X) hr
  rw [inv_div,ha.2,smul_smul] at hb
  rw [position,shift_accel,hb]
  have hs (r : ℝ) (h : 0 < r) : (√(M.spread X) / r)^2 * (-M.binding X / M.spread X) =
      -(strength M X / r ^ 2) / √(M.spread X) := by
    rw [strength,div_pow,Real.sq_sqrt hi.le]
    field_simp
  rw [hs _ hp]
  exact (((speedIn_deriv he (strength_pos M hx) ht).div_const _).smul_const _).add_const _

end PositiveTime

end Horizon

end ThreeBody.Space
