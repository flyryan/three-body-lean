module

public import ThreeBody.SpaceFlyoutMomentsLog

/-! # Explicit distance thresholds before and after the last change of sign -/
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
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
lemma lead_near (hp : 1 ≤ p) (hu : p ≤ 1000001/1000000) (hr : 30000 ≤ R) :
    452669/1000000 ≤ lead p R := by
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) hr
  suffices 5932/1000000 ≤ (3/500-2/R)/p^2 by
    unfold lead
    linarith only [this]
  rw [le_div_iff₀ (by positivity)]
  have hr' : 2/R ≤ 2/30000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
  linarith only [hr',pow_le_pow_left₀ (zero_le_one.trans hp) hu 2]

lemma at_speed (hk : |k| ≤ 1/100000) (hu : p ≤ 1000001/1000000) (n : ℕ) :
    |p * track F (F.tick n)^2*(target p k-Slow.measure n p k) -
      lead p (track F (F.tick n))| ≤ 138/1000000 := by
  have hr : 500 ≤ track F (F.tick n) := extent F.trial (F.ray.nonneg (F.tick_nonneg n))
  rw [F.measure_eq]
  apply (stationary F hk (F.tick_nonneg n) (F.v_zero n)
    (by norm_num : (0:ℝ) < 3/1000) (by linarith only [hr,hu])).trans
  norm_num

lemma before (hk : |k| ≤ 1/100000) (hu : p ≤ 1000001/1000000)
    (hl : 4622/10^13 < target p k) (hj : Slow.measure n p k ≤ 0) :
    track F (F.tick n) < 31301 := by
  have hp := F.trial.fast
  have hR : 500 ≤ track F (F.tick n) := extent F.trial (F.ray.nonneg (F.tick_nonneg n))
  have hh := (abs_le.mp (at_speed F hk hu n)).2
  have hc := (lead_bounds hp hR).2
  by_contra! hr
  have hbig := pow_le_pow_left₀ (by norm_num) hr 2
  have hm : 4622/10^13 ≤ target p k - Slow.measure n p k := by linarith only [hl,hj]
  have hf := mul_le_mul (mul_le_mul hp hbig (by norm_num) (by positivity)) hm
    (by norm_num) (by positivity)
  linarith only [hf,hh,hc]

lemma after (hk : |k| ≤ 1/100000) (hu : p ≤ 1000001/1000000)
    (hh : target p k < 4691/10^13) (hj : 0 < Slow.measure n p k) :
    31059 < track F (F.tick n) := by
  have hp := F.trial.fast
  have hR : 500 ≤ track F (F.tick n) := extent F.trial (F.ray.nonneg (F.tick_nonneg n))
  have h₁ := (abs_le.mp (at_speed F hk hu n)).1
  have h₂ := (lead_bounds hp hR).1
  have h₃ {b : ℝ} (hb : track F (F.tick n) ≤ b) :
      p*track F (F.tick n)^2*(target p k-Slow.measure n p k) ≤
        1000001/1000000*b^2*(4691/10^13) := by
    have hr := track_pos F (F.tick_nonneg n)
    have hm : target p k - Slow.measure n p k ≤ 4691/10^13 := by linarith only [hh,hj]
    apply (mul_le_mul_of_nonneg_left hm (show 0 ≤ p*track F (F.tick n)^2 by positivity)).trans
    gcongr
  have h₄ : 30000 ≤ track F (F.tick n) := by
    by_contra! h
    linarith only [h₁,h₂,h₃ h.le]
  by_contra! h
  linarith only [h₁,lead_near hp hu h₄,h₃ h]

end Tidal.Shooting.Moments

end ThreeBody.Space
