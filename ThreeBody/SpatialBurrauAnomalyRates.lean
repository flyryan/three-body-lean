module

public import ThreeBody.SpatialBurrauHarmonic

/-! # The drifting clock and first harmonic coordinate of a disturbed Kepler pair -/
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

def driftK (x y W : E) : ℝ := -⟪y,W⟫ / scale x y

def omega (x y : E) := scale x y / ‖x‖

def driftC (x y W : E) : E :=
  -(⟪x,W⟫/9) • y - (⟪x,y⟫/9) • W

def driftS (x y W : E) : E :=
  (driftK x y W/scale x y) • sinPart x y + (scale x y*‖x‖/9) • W

def driftQ (x y W : E) : ℝ :=
  (driftK x y W/scale x y) * offset x y + (scale x y/9)*⟪x,W⟫

lemma scale_rate (h : Bound (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t) :
    HasDerivAt (fun a => scale (u a) (v a)) (driftK (u t) (v t) W) t := by
  have hp := h.pos
  have hk := h.scale_pos
  have he : 0 < 18/‖u t‖-‖v t‖^2 := by linarith only [h.energy]
  have hr := ((hasDerivAt_const t (18:ℝ)).div (radial_rate hp hu) hp.ne').sub hv.norm_sq
  convert! hr.sqrt he.ne' using 1
  simp only [pull,inner_sub_right,real_inner_smul_right,real_inner_comm (v t) (u t),
    Pi.div_apply,Pi.sub_apply]
  unfold driftK scale
  field_simp
  ring

lemma cos_rate (h : Bound (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-(9:ℝ) • pull (u t)) t) :
    HasDerivAt (fun a => cosPart (u a) (v a))
      (omega (u t) (v t) • sinPart (u t) (v t)+driftC (u t) (v t) W) t := by
  have hp := h.pos
  have hr := ((hasDerivAt_const t (1:ℝ)).div (radial_rate hp hu) hp.ne').smul hu
  have hz := ((hu.inner ℝ hv).div_const 9).smul hv
  convert! hr.sub hz using 1
  ext i
  simp only [omega,sinPart,driftC,pull,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Pi.div_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring_nf
  rw [h.sq]
  field_simp
  ring

end Anomaly

end Burrau

end ThreeBody.Space
