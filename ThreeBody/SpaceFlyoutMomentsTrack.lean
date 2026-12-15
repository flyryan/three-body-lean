module

public import ThreeBody.SpaceFlyoutMomentsResidual

/-! # Comparison between the two clocks and the exterior radius -/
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
lemma track_zero : track F 0 = 500 := by
  rw [track,F.ray.start,initial_radius F.trial.run]

lemma track_grows (hs : 0 ≤ s) (ht : s ≤ t) : track F s ≤ track F t := by
  apply increase ht
  intro u hu
  have hx := hs.trans hu.1
  refine ⟨_,track_deriv F hx,mul_nonneg ?_ (F.size hx).1⟩
  exact le_trans (by have := F.trial.fast; positivity) (pace_control F hx).1

lemma track_order (hs : 0 ≤ s) :
    500 + 9939/10000*p*F.α s ≤ track F s ∧
      track F s ≤ 500 + 100001/100000*p*F.α s := by
  have h₁ : track F 0 - 9939/10000*p*F.α 0 ≤ track F s - 9939/10000*p*F.α s := by
    apply increase (p₀:=fun t => track F t - 9939/10000*p*F.α t) hs
    intro u hu
    have ha : HasDerivAt F.α (F.radius u) u := F.ray.rate u hu.1
    refine ⟨_,(track_deriv F hu.1).sub (ha.const_mul _),?_⟩
    rw [←sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (pace_control F hu.1).1) (F.size hu.1).1
  have h₂ : 100001/100000*p*F.α 0 - track F 0 ≤ 100001/100000*p*F.α s - track F s := by
    apply increase (p₀:=fun t => 100001/100000*p*F.α t - track F t) hs
    intro u hu
    have ha : HasDerivAt F.α (F.radius u) u := F.ray.rate u hu.1
    refine ⟨_,(ha.const_mul _).sub (track_deriv F hu.1),?_⟩
    rw [←sub_mul]
    exact mul_nonneg (sub_nonneg.mpr (pace_control F hu.1).2) (F.size hu.1).1
  rw [track_zero,F.ray.start] at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

lemma track_top : Tendsto (track F) atTop atTop := by
  have hr : Tendsto (rho mass F.f) atTop atTop := tendsto_atTop_mono'
    atTop (Eventually.of_forall fun _ => sub_le_self _ (by norm_num : (0:ℝ)≤2)) F.trial.tail.widen
  exact hr.comp F.ray.future

lemma compound_limit (hk : |k| ≤ 1/100000) :
    Tendsto (compound F) atTop (𝓝 (target p k)) := by
  have hr := track_top F
  have hj := F.trial.signed_limit.comp F.ray.future
  have hx := Kick.small (a:=fun t => A F.f (F.α t)) (by decide : 3 ≠ (0:ℕ)) hr 3
    (fun _ ht => (data F hk ht).first_bound)
  have hy := Kick.small (a:=fun t => 3*p*B₂ F.f (F.α t)) (by decide : 4 ≠ (0:ℕ)) hr |3*p|
    (fun _ ht => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (data F hk ht).second_bound)
  unfold compound Kick.balance
  simpa only [add_zero,mul_zero,track,Function.comp_def] using
    ((hj.add (main_limit p hr)).add ((hx.add hy).const_mul (3/25)))

end Tidal.Shooting.Moments

end ThreeBody.Space
