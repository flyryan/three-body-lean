module

public import ThreeBody.SpatialKeplerFrame

/-! # Differentiation of both spatial and scalar components of the frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {u v : ℝ → E}

def driftK (k : ℝ) (x y W : E) : ℝ := -⟪y,W⟫ / root k x y

def driftC (k : ℝ) (x y W : E) : E :=
  -(⟪x,W⟫/k) • y - (⟪x,y⟫/k) • W

def driftS (k : ℝ) (x y W : E) : E :=
  (driftK k x y W/root k x y) • axisV k x y + (root k x y*‖x‖/k) • W

def driftQ (k : ℝ) (x y W : E) : ℝ :=
  (driftK k x y W/root k x y) * eccS k x y + (root k x y/k)*⟪x,W⟫

lemma scale_rate (h : BoundState k (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-k • pull (u t)) t) :
    HasDerivAt (fun a => root k (u a) (v a)) (driftK k (u t) (v t) W) t := by
  have hp := h.pos
  have hμ := h.gravity
  have hk := h.positive
  have he : 0 < (2*k)/‖u t‖-‖v t‖^2 := h.energy
  have hr := ((hasDerivAt_const t (2*k)).div (radial_rate hp hu) hp.ne').sub hv.norm_sq
  convert! hr.sqrt he.ne' using 1
  simp only [pull,inner_sub_right,real_inner_smul_right,real_inner_comm (v t) (u t),
    Pi.div_apply,Pi.sub_apply]
  unfold driftK root
  field_simp
  ring

lemma cos_rate (h : BoundState k (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-k • pull (u t)) t) :
    HasDerivAt (fun a => axisU k (u a) (v a))
      (omega k (u t) (v t) • axisV k (u t) (v t)+driftC k (u t) (v t) W) t := by
  have hp := h.pos
  have hμ := h.gravity
  have hr := ((hasDerivAt_const t (1:ℝ)).div (radial_rate hp hu) hp.ne').smul hu
  have hz := ((hu.inner ℝ hv).div_const k).smul hv
  convert! hr.sub hz using 1
  ext i
  simp only [omega,axisV,driftC,pull,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,Pi.div_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring_nf
  rw [h.sq]
  field_simp
  ring

lemma sin_rate (h : BoundState k (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-k • pull (u t)) t) :
    HasDerivAt (fun a => axisV k (u a) (v a))
      (-(omega k (u t) (v t)) • axisU k (u t) (v t)+driftS k (u t) (v t) W) t := by
  have hp := h.pos
  have hμ := h.gravity
  have hk := h.positive
  have hr := ((scale_rate h hu hv).mul (radial_rate hp hu)).div_const k
  convert! hr.smul hv using 1
  ext i
  simp only [omega,axisU,driftS,axisV,pull,Pi.mul_apply,PiLp.smul_apply,PiLp.add_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring

lemma eccS_rate (h : BoundState k (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-k • pull (u t)) t) :
    HasDerivAt (fun a => eccS k (u a) (v a))
      (omega k (u t) (v t)-freq k (u t) (v t)+driftQ k (u t) (v t) W) t := by
  have hp := h.pos
  have hμ := h.gravity
  have hk := h.positive
  have hr := ((scale_rate h hu hv).mul (hu.inner ℝ hv)).div_const k
  convert! hr using 1
  simp only [omega,freq,driftQ,eccS,pull,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp
  linear_combination -root k (u t) (v t) * h.identity


def driftD (k : ℝ) (x y W : E) : ℝ :=
  -2*root k x y*driftK k x y W*‖x‖/k

lemma eccC_rate (h : BoundState k (u t) (v t)) (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (W-k • pull (u t)) t) :
    HasDerivAt (fun a => eccC k (u a) (v a))
      (-(omega k (u t) (v t))*eccS k (u t) (v t)+driftD k (u t) (v t) W) t := by
  have hp := h.pos
  have hμ := h.gravity
  have hr := (((scale_rate h hu hv).pow 2).mul (radial_rate hp hu)).div_const k
  convert! hr.const_sub 1 using 1
  norm_num [omega,eccS,driftD,Pi.pow_apply]
  field_simp
  ring

lemma eccS_identity (h : BoundState k x y) :
    omega k x y - freq k x y = omega k x y * eccC k x y := by
  have hp := h.pos
  have hk := h.gravity
  rw [eccC,omega,freq]
  field_simp

end Tidal.Scattering

end ThreeBody.Space
