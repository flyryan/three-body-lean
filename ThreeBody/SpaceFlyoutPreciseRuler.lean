module

public import ThreeBody.SpaceFlyoutPreciseTravel
public import ThreeBody.SpaceFlyoutPreciseDate

/-! # A rational ruler near the selected passes -/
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
set_option maxHeartbeats 1200000 in
lemma log_two_local : 415888308/10^8 ≤ 6*Real.log 2 ∧ 6*Real.log 2 ≤ 415888309/10^8 := by
  have h := Real.abs_log_sub_add_sum_range_le
    (show |(1/2:ℝ)| < 1 by norm_num) 32
  norm_num [Finset.sum_range_succ] at h
  rw [show (1:ℝ)/2 = 2⁻¹ from one_div _,Real.log_inv] at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

lemma log_clock (hr : 0 < R) :
    415888308/10^8 - (32000-R)/R ≤ Real.log (R/500) ∧
    Real.log (R/500) ≤ 415888309/10^8 - (32000-R)/32000 := by
  have hx : R/500 = R/32000*2^6 := by ring
  have hh := Real.log_le_sub_one_of_pos (show 0 < R/32000 by positivity)
  have hu := Real.log_le_sub_one_of_pos (show 0 < (R/32000)⁻¹ by positivity)
  rw [Real.log_inv,show (R/32000)⁻¹ - 1 = (32000-R)/R by field_simp] at hu
  rw [hx,Real.log_mul (by positivity) (by norm_num),Real.log_pow]
  push_cast
  constructor <;> linarith only [hh,hu,log_two_local.1,log_two_local.2]

def earliest (R : ℝ) :=
  slopeLo*(R-500) - bend*(415888309/10^8-(32000-R)/32000) + 27/2*(1/500-1/R)

def latest (R : ℝ) :=
  slopeHi*(R-500) - bend*(415888308/10^8-(32000-R)/R) + 71/5*(1/500-1/R)

lemma rule_lo (hr : 0 < R) : earliest R ≤ travel slopeLo (27/2) R := by
  unfold earliest travel
  have hb : 0 ≤ bend := by norm_num [bend]
  linarith only [mul_le_mul_of_nonneg_left (log_clock hr).2 hb]

lemma rule_hi (hr : 0 < R) : travel slopeHi (71/5) R ≤ latest R := by
  unfold latest travel
  have hb : 0 ≤ bend := by norm_num [bend]
  linarith only [mul_le_mul_of_nonneg_left (log_clock hr).1 hb]

structure Mark (n : ℕ) (a b : ℝ) : Prop where
  floor : 500 ≤ a
  forward : latest a < 1570796296/10^9*((n:ℝ)+1/2)
  backward : 1570796358/10^9*((n:ℝ)+1/2) < earliest b
  cap : 500 ≤ b

theorem fixed_range (hk : |k| ≤ 1/100000) (hp : p ≤ 1+3/10^10) (hm : Mark n a b) :
    Moments.track F (F.tick n) ∈ Icc a b := by
  have ht := F.tick_nonneg n
  have hr : 500 ≤ Moments.track F (F.tick n) := extent F.trial (F.ray.nonneg ht)
  have h := clock_bounds F hk hp ht
  have hc := precise_calendar F hk n
  unfold Sweep.date at hc
  constructor
  · by_contra! hx
    have hz := travel_mono (by norm_num [slopeHi] : 1 ≤ slopeHi)
      (by norm_num : (0:ℝ) ≤ 71/5) hr hx.le
    exact hm.forward.not_ge (hc.1.trans (h.2.trans (hz.trans
      (rule_hi (by linarith only [hm.floor])))))
  by_contra! hx
  have hz := travel_mono (by norm_num [slopeLo] : 1 ≤ slopeLo)
      (by norm_num : (0:ℝ) ≤ 27/2) hm.cap hx.le
  exact hm.backward.not_ge ((rule_lo (by linarith only [hm.cap])).trans
    (hz.trans (h.1.trans hc.2)))

end Tidal.Shooting.Precise

end ThreeBody.Space
