module

public import ThreeBody.SpatialTuneControl

/-! # Direction bounds on the entire tube of near-radial launches -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

open Tilt (base_norm axis_norm pace_min initial_radius initial_offset oblique torque_sign drive factor factor_rate factor_pos)
open RadialPhase (response)

namespace Trial
variable (H : Trial p k D f)
include H

lemma inner_direction (ht : 0 ≤ t) :
    ‖pair (f t) - lengthAt f t • base‖ ≤
      2 * |signed f t| + lengthAt f t / 1000 := by
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  have hx := H.leg.vector_dist (t:=t) ht
  rw [H.norm_spin ht,show gm mass = 2 by norm_num [gm,mass]] at hx
  rw [show pair (f t) - lengthAt f t • base =
    (pair (f t) + lengthAt f t • lenz mass f t) -
      lengthAt f t • (lenz mass f t + base) by rw [smul_add]; abel]
  apply (norm_sub_le _ _).trans
  rw [hx,norm_smul_of_nonneg hr]
  have h := mul_le_mul_of_nonneg_right (H.unit_motion ht) (abs_nonneg (signed f t))
  change lengthAt f t * _ * _ ≤ _ at h
  have he := mul_le_mul_of_nonneg_left (H.eccentric ht) hr
  linarith only [h,he,abs_nonneg (signed f t)]


lemma outer_direction (ht : 0 ≤ t) :
    ‖jacobi mass f t - (500+p*t) • axis‖ ≤ (500+p*t)/70 := by
  let z := fun u : ℝ => jacobi mass f u - (500+p*u) • axis
  have hh (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt z (deriv (jacobi mass f) u - p • axis) u := by
    have hd : HasDerivAt (fun s => 500+p*s) p u := by
      simpa using (((hasDerivAt_id' u).const_mul p).const_add 500)
    exact (Ejection.spectator_diff (H.physical hu) (H.tail.apart hu)).hasDerivAt.sub
      (hd.smul_const axis)
  have hz : z 0 = 0 := by simp [z,jacobi,H.run.position,initial_offset]
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f' := fun u => deriv (jacobi mass f) u - p • axis) (a:=0) (b:=t) (C:=1/70)
    (fun u hu => (hh u hu.1).hasDerivWithinAt) (fun u hu => (H.course hu.1).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith only [H.fast])))
    t (right_mem_Icc.mpr ht)
  rw [hz,sub_zero] at he
  exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_right H.fast ht])

lemma scale_pos (ht : 0 ≤ t) : 0 < 500+p*t := by
  have hp : 0 < p := zero_lt_one.trans_le H.fast
  positivity

end Trial

end Tidal.Shooting.Slow

end ThreeBody.Space
