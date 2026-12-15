module

public import ThreeBody.SpaceFlyoutPreciseTail

/-! # Residual of the corrected angular momentum, uniformly along the outward leg -/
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
structure Focus (p k : ℝ) : Prop where
  initial : |k| ≤ 1/100000
  speed : p ≤ 1+3/10^10
  small : |target p k| ≤ 1/10^9

def corrected (t : ℝ) :=
  F.spin t + reserve (Moments.track F t) + 3/25 *
    (A F.f (F.α t)/Moments.track F t^3 + 3*cruise*B₂ F.f (F.α t)/Moments.track F t^4)

lemma flux_cost (H : Focus p k) (hs : 0 ≤ s) (hb : 30000 ≤ Moments.track F s) :
    ∃ w, HasDerivAt (corrected F) w s ∧ ‖w‖ ≤ F.radius s * (31/10^8/Moments.track F s^3) := by
  have ht := F.ray.nonneg hs
  have ha : 0 < rho mass F.f (F.α s) := track_pos F hs
  have hα : HasDerivAt F.α (F.radius s) s := F.ray.rate s hs
  have hmain := (reserve_rate ha (outer_deriv F.trial ht)).comp s hα
  have hh := track_deriv F hs
  have he := ((Steps.turn_rate F hs).add hmain).add
    (((third_rate (track_pos F hs) hh (first_law F hs)).add
      (fourth_rate (track_pos F hs) hh (second_law F hs) cruise)).const_mul (3/25))
  unfold Moments.track at he
  rw [regroup ha] at he
  refine ⟨_,he,?_⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (F.size hs).1,abs_div,
    abs_of_pos (by positivity : 0 < rho mass F.f (F.α s)^3)]
  have hd := data F H.initial hs
  have hu : 99/100 ≤ radialSpeed mass F.f (F.α s) := by
    linarith only [(pace_control F hs).1,F.trial.fast]
  have hv := cruise_law F H.initial H.speed hs
  have hx := drag hb hu hv hd.first_bound hd.second_bound hd.second_diff
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (drift_cost (torque_error F H.initial hs hb H.small)
      (polish hu hb hv) (defect_bound hd (heat_exact F H.initial hs)) hx)
      (by positivity)) (F.size hs).1

lemma reserve_limit : Tendsto (fun u => reserve (Moments.track F u)) atTop (𝓝 0) := by
  have hr := track_top F
  have h₀ := tendsto_const_nhds (x:=(2/cruise^2:ℝ)) |>.div_atTop hr
  have hm := ((tendsto_const_nhds (x:=(1:ℝ))).sub h₀).div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hr)
  simpa only [reserve,Function.comp_def,mul_zero] using hm.const_mul (9/20/cruise)

lemma corrected_limit (hk : |k| ≤ 1/100000) :
    Tendsto (corrected F) atTop (𝓝 (target p k)) := by
  have hr := track_top F
  have hj := F.trial.signed_limit.comp F.ray.future
  have hx := Kick.small (a:=fun t => A F.f (F.α t)) (by decide : 3 ≠ (0:ℕ)) hr 3
    (fun _ ht => (data F hk ht).first_bound)
  have hy := Kick.small (a:=fun t => 3*cruise*B₂ F.f (F.α t))
    (by decide : 4 ≠ (0:ℕ)) hr |3*cruise|
    (fun _ ht => by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (data F hk ht).second_bound)
  unfold corrected
  simpa only [Sweep.spin,add_zero,mul_zero,Moments.track,Function.comp_def] using
    ((hj.add (reserve_limit F)).add ((hx.add hy).const_mul (3/25)))

end Tidal.Shooting.Precise

end ThreeBody.Space
