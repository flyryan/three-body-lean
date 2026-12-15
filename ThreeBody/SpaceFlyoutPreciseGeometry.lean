module

public import ThreeBody.SpaceFlyoutPreciseRuler

/-! # Directional errors in the low-spin tail -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
lemma small_spin (hs : 0 ≤ s) (hb : 30000 ≤ Moments.track F s)
    (ht : |target p k| ≤ 1/10^9) : |F.spin s| ≤ 7/10^9 := by
  have hu := F.trial.uncertainty (F.ray.nonneg hs)
  have hr : 29998 ≤ clearance mass 2 F.f (F.α s) := by
    unfold clearance
    unfold Moments.track at hb
    linarith only [hb]
  have hv := mul_le_mul (Tilt.pace_min F.trial.fast) (pow_le_pow_left₀
    (show (0:ℝ) ≤ 29998 by norm_num) hr 2) (by norm_num) (F.trial.tail.pace.le)
  apply (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub (F.spin s) (target p k))).trans
  rw [abs_sub_comm]
  exact (add_le_add (hu.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv)) ht).trans (by norm_num)

lemma late_face (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) (hb : 30000 ≤ Moments.track F s)
    (ht : |target p k| ≤ 1/10^9) :
    ‖pair (F.f (F.α s)) - F.radius s • base‖ ≤ 12/10^9 := by
  have hv := F.ray.nonneg hs
  have hd := F.trial.leg.vector_dist (t:=F.α s) hv
  rw [F.trial.norm_spin hv,central] at hd
  have hm := mul_le_mul (F.trial.unit_motion hv) (small_spin F hs hb ht)
    (abs_nonneg _) (by norm_num)
  rw [show pair (F.f (F.α s)) - F.radius s • base =
    pair (F.f (F.α s)) + F.radius s • shapeVector F s -
    F.radius s • (shapeVector F s+base) by module]
  apply (norm_sub_le _ _).trans
  unfold shapeVector Sweep.radius
  rw [hd,norm_smul_of_nonneg (show 0 ≤ lengthAt F.f (F.α s) from norm_nonneg _)]
  have hx := mul_le_mul (F.size hs).2 (shape_exact F hk hs) (norm_nonneg _) (by norm_num)
  change lengthAt F.f (F.α s)*_ * |signed F.f (F.α s)| ≤ _ at hm
  change lengthAt F.f (F.α s)*‖lenz mass F.f (F.α s)+base‖ ≤ _ at hx
  linarith only [hm,hx]

variable (g : Trial p k D f)
include g

lemma axis_refined (ht : 0 ≤ t) :
    ‖face (jacobi mass f t) - axis‖ ≤ 2/10^8 := by
  have hi : face (jacobi mass f 0) = axis := by
    rw [face,show jacobi mass f 0 = Flyout.offset mass (f 0) from rfl,g.run.position,
      offset_norm,initial_offset,smul_smul,inv_mul_cancel₀ (by norm_num),one_smul]
  let b := fun s => (1/100000) / rho mass f s
  let n := fun s => face (jacobi mass f s)
  have he : ‖n t - n 0‖ ≤ b 0 - b t := by
    apply displacement ht
    intro s hs
    have hp : 0 < rho mass f s := far g hs.1
    have hc := outer_deriv g hs.1
    refine ⟨_,_,(hc.inv hp.ne').smul (outskirts g hs.1),
      (hasDerivAt_const s (1/100000:ℝ)).div hc hp.ne',?_⟩
    change ‖‖jacobi mass f s‖⁻¹ • deriv (jacobi mass f) s +
      (-Early.outward (jacobi mass f s) (deriv (jacobi mass f) s)/‖jacobi mass f s‖^2) •
        jacobi mass f s‖ ≤ _
    rw [face_rate (far g hs.1),zero_mul,zero_sub,neg_div,neg_neg]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    linarith only [show ‖moment (jacobi mass f s) (deriv (jacobi mass f) s)‖ ≤ 1/200000 from small_outside g hs.1,Shift.Cost.lower g hs.1,g.fast]
  have hc : 0 < rho mass f t := far g ht
  unfold n b at he
  rw [hi,initial_radius g.run] at he
  exact he.trans ((sub_le_self _ (by positivity)).trans (by norm_num))

end Tidal.Shooting.Precise

end ThreeBody.Space
