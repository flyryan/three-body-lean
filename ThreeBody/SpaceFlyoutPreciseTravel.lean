module

public import ThreeBody.SpaceFlyoutPreciseReciprocal

/-! # A two-sided logarithmic clock with explicit coefficients -/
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
def travel (a c R : ℝ) := a*(R-500) - bend*Real.log (R/500) + c*(1/500-1/R)

lemma travel_zero (a c : ℝ) : travel a c 500 = 0 := by
  rw [travel,div_self (by norm_num),Real.log_one];ring

lemma travel_deriv (a c : ℝ) (h : 0 < R) : HasDerivAt (travel a c) (fall a c (1/R)) R := by
  have hR := hasDerivAt_id' R
  convert! (((hR.sub_const 500).const_mul a).sub
    (((hR.div_const 500).log (by positivity)).const_mul bend)).add
      (((hasDerivAt_const R (1/500:ℝ)).sub
        ((hasDerivAt_const R (1:ℝ)).div hR h.ne')).const_mul c) using 1
  unfold fall
  field_simp;ring

lemma travel_mono (ha : 1 ≤ a) (hc : 0 ≤ c) (hr : 500 ≤ r) (ht : r ≤ R) :
    travel a c r ≤ travel a c R := by
  apply increase ht
  intro t h
  have hs := hr.trans h.1
  have hp : 0 < t := by linarith only [hs]
  refine ⟨_,travel_deriv a c hp,?_⟩
  unfold fall bend
  linarith only [ha,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<500) hs,
     mul_nonneg hc (sq_nonneg (1/t))]

lemma clock_bounds (hk : |k| ≤ 1/100000) (hp : p ≤ 1+3/10^10) (hs : 0 ≤ s) :
    travel slopeLo (27/2) (Moments.track F s) ≤ F.α s ∧
    F.α s ≤ travel slopeHi (71/5) (Moments.track F s) := by
  have h₁ := increase (p₀:=fun t => F.α t-travel slopeLo (27/2) (Moments.track F t)) hs (by
    intro u hu
    have h : HasDerivAt F.α (F.radius u) u := F.ray.rate u hu.1
    refine ⟨_,h.sub ((travel_deriv _ _ (track_pos F hu.1)).comp u (track_deriv F hu.1)),?_⟩
    linarith only [mul_le_mul_of_nonneg_right (clock_guard F hk hp hu.1).1 (F.size hu.1).1])
  have h₂ := increase (p₀:=fun t => travel slopeHi (71/5) (Moments.track F t)-F.α t) hs (by
    intro u hu
    have h : HasDerivAt F.α (F.radius u) u := F.ray.rate u hu.1
    refine ⟨_,((travel_deriv _ _ (track_pos F hu.1)).comp u (track_deriv F hu.1)).sub h,?_⟩
    linarith only [mul_le_mul_of_nonneg_right (clock_guard F hk hp hu.1).2 (F.size hu.1).1])
  rw [track_zero,travel_zero,F.ray.start] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

end Tidal.Shooting.Precise

end ThreeBody.Space
