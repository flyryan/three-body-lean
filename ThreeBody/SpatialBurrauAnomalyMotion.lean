module

public import ThreeBody.SpatialBurrauAnomalyRates

/-! # The instantaneous eccentric anomaly and its time correction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

namespace Anomaly
variable {u v : ℝ → E} {N : E}

lemma sin_rate (h : Bound (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t) :
    HasDerivAt (fun a => sinPart (u a) (v a))
      (-(omega (u t) (v t)) • cosPart (u t) (v t)+driftS (u t) (v t) W) t := by
  have hp := h.pos
  have hk := h.scale_pos
  have hr := ((scale_rate h hu hv).mul (radial_rate hp hu)).div_const 9
  convert! hr.smul hv using 1
  ext i
  simp only [omega,cosPart,driftS,sinPart,pull,Pi.mul_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

lemma offset_rate (h : Bound (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t) :
    HasDerivAt (fun a => offset (u a) (v a))
      (omega (u t) (v t)-freq (u t) (v t)+driftQ (u t) (v t) W) t := by
  have hp := h.pos
  have hk := h.scale_pos
  have hr := ((scale_rate h hu hv).mul (hu.inner ℝ hv)).div_const 9
  convert! hr using 1
  simp only [omega,freq,driftQ,offset,pull,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  linear_combination -scale (u t) (v t) * h.energy_id

end Anomaly

end Burrau

end ThreeBody.Space
