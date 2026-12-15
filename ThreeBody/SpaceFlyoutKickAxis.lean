module

public import ThreeBody.SpaceFlyoutKickConserve

/-! # Angular drift scaled by the square of the exterior radius -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

open RadialPhase (instant outside)
variable {R u F W j' : ℝ}

namespace Kick

def face (x : E) := ‖x‖⁻¹ • x

lemma face_norm (hx : 0 < ‖x‖) : ‖face x‖ = 1 := by
  rw [face,norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']

lemma area_eq (hx : 0 < ‖x‖) (y : E) :
    ‖y‖^2 - Early.outward x y ^2 = (‖moment x y‖ / ‖x‖)^2 := by
  rw [div_pow,moment_norm,Early.outward]
  field_simp

lemma face_rate (hx : 0 < ‖x‖) (y : E) :
    ‖‖x‖⁻¹ • y + (-Early.outward x y/‖x‖^2) • x‖ = ‖moment x y‖ / ‖x‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow (‖_‖) ‖x‖,
    mul_pow (‖_‖) ‖y‖,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm x y,div_pow ‖moment x y‖,moment_norm,
    Early.outward]
  field_simp
  ring

end Kick

open Kick
namespace Chosen
variable (g : Chosen p k D f)
include g

lemma outskirts (ht : 0 ≤ t) :
    HasDerivAt (jacobi mass f) (deriv (jacobi mass f) t) t :=
  (Flyout.offset_deriv mass (g.newton ht).1).differentiableAt.hasDerivAt

lemma close_axis (ht : 0 ≤ t) :
    ‖face (jacobi mass f t) - axis‖ ≤ 1/10000000 := by
  have hi : face (jacobi mass f 0) = axis := by
    rw [face,show jacobi mass f 0 = Flyout.offset mass (f 0) from rfl,g.run.position,
      offset_norm,initial_offset,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  let b := fun s => (1/100000) / rho mass f s
  let n := fun s => face (jacobi mass f s)
  have he : ‖n t - n 0‖ ≤ b 0 - b t := by
    apply displacement ht
    intro s hs
    have hp : 0 < rho mass f s := g.far hs.1
    have hc := g.out_rate hs.1
    refine ⟨_,_,(hc.inv hp.ne').smul (g.outskirts hs.1),
      (hasDerivAt_const s (1/100000:ℝ)).div hc hp.ne',?_⟩
    change ‖‖jacobi mass f s‖⁻¹ • deriv (jacobi mass f) s +
      (-Early.outward (jacobi mass f s) (deriv (jacobi mass f) s)/‖jacobi mass f s‖^2) •
        jacobi mass f s‖ ≤ _
    rw [face_rate (g.far hs.1),zero_mul,zero_sub,neg_div,neg_neg]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [g.transverse hs.1,g.out_lower hs.1,g.fast]
  have hc : 0 < rho mass f t := g.far ht
  unfold n b at he
  rw [hi,initial_radius g.run] at he
  exact he.trans ((sub_le_self _ (by positivity)).trans (by norm_num))

lemma slow_cross (ht : 0 ≤ t) :
    |‖deriv (jacobi mass f) t‖^2 - radialSpeed mass f t ^2| ≤ 1/1000000000000 := by
  have hr := g.out_bound ht
  change 500 ≤ ‖jacobi mass f t‖ at hr
  rw [radialSpeed,area_eq (g.far ht),abs_of_nonneg (sq_nonneg _)]
  have h : ‖moment (jacobi mass f t) (deriv (jacobi mass f) t)‖ / ‖jacobi mass f t‖ ≤
      1/1000000 := by
    rw [div_le_iff₀ (g.far ht)]
    linarith only [g.transverse ht,hr]
  exact (pow_le_pow_left₀ (by positivity) h 2).trans (by norm_num)

end Chosen

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
