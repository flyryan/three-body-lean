module

public import ThreeBody.SpatialPositiveForced
public import ThreeBody.RadialSeriesIncoming

/-! # Matching an incoming radial arc to the full initial data -/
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

def strength (M : Masses) (X : Triple3) := M.binding X * √(M.spread X)

lemma strength_pos (M : Masses) (hx : Sundman.ordinary X) : 0 < strength M X :=
  mul_pos (Sundman.binding_pos M hx) (Real.sqrt_pos.mpr (Sundman.size_pos M hx))

lemma kinetic_eq (hx : Sundman.ordinary X) (ha : RadialTime.Aligned M X V₀) :
    (M.relative X V₀)^2 = M.spread X * M.spread V₀ := by
  have hi := Sundman.size_pos M hx
  have hv := ha.speed_sq hi
  rw [div_pow,Real.sq_sqrt hi.le,div_eq_iff hi.ne',mul_comm] at hv
  exact hv

lemma strength_eq (hx : Sundman.ordinary X) (ha : RadialTime.Aligned M X V₀) :
    effective (M.energyOf X V₀) (M.spread X) (M.relative X V₀) = strength M X := by
  have hi := Sundman.size_pos M hx
  rw [effective,kinetic_eq hx ha,strength,Masses.energyOf,div_eq_iff (by positivity)]
  rw [show M.binding X * √(M.spread X) * (2 * √(M.spread X)) =
    2*M.binding X * (√(M.spread X))^2 by ring,Real.sq_sqrt hi.le]
  ring

lemma inwards (hx : Sundman.ordinary X) (ha : RadialTime.Aligned M X V₀) :
    2*M.energyOf X V₀*M.spread X < (M.relative X V₀)^2 := by
  have hi := Sundman.size_pos M hx
  have hb := Sundman.binding_pos M hx
  rw [kinetic_eq hx ha,Masses.energyOf]
  linarith only [mul_pos hi hb]

theorem first_integral (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0) (ha : RadialTime.Aligned M X V₀) :
    firstTime M X V₀ = flightTime (M.energyOf X V₀) (strength M X) √(M.spread X) := by
  have hi := Sundman.size_pos M hx
  have hp := strength_pos M hx
  have hh := (strength_eq hx ha).symm
  rw [flight_series he hp hi,hh,fitted_time he hi hd (hp.trans_eq hh)]
  rfl

theorem relative_speed (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0) (ha : RadialTime.Aligned M X V₀) :
    -escapeSpeed (M.energyOf X V₀) (strength M X) √(M.spread X) =
      M.relative X V₀ / √(M.spread X) := by
  have hi := Sundman.size_pos M hx
  have hr := Real.sqrt_pos.mpr hi
  have hb := Sundman.binding_pos M hx
  rw [neg_eq_iff_eq_neg,← sq_eq_sq₀ (escape_pos he (strength_pos M hx) hr).le
    (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hd.le hr.le)),
    neg_sq,ha.speed_sq hi,escapeSpeed,strength,mul_div_cancel_right₀ _ hr.ne',
    Real.sq_sqrt (by positivity),Masses.energyOf]
  ring

end PositiveTime

end Horizon

end ThreeBody.Space
