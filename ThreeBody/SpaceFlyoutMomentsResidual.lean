module

public import ThreeBody.SpaceFlyoutMomentsBudget

/-! # A differentiated impulse bound with no division by the inner radius -/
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
def track (s : ℝ) := rho mass F.f (F.α s)
def compound (s : ℝ) := Kick.balance p F.f (F.α s)

lemma track_pos (hs : 0 ≤ s) : 0 < track F s :=
  far F.trial (F.ray.nonneg hs)

lemma track_deriv (hs : 0 ≤ s) :
    HasDerivAt (track F) (radialSpeed mass F.f (F.α s)*F.radius s) s :=
  (outer_deriv F.trial (F.ray.nonneg hs)).comp s (F.ray.rate s hs)

lemma residual {γ : ℝ} (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) (hg : p ≤ γ*track F s) :
    ∃ w, HasDerivAt (compound F) w s ∧ ‖w‖ ≤ F.radius s * (budget γ/track F s^3) := by
  have ht := F.ray.nonneg hs
  have hp := zero_lt_one.trans_le F.trial.fast
  have ha : 0 < rho mass F.f (F.α s) := track_pos F hs
  have hα : HasDerivAt F.α (F.radius s) s := F.ray.rate s hs
  have hmain := (main_rate hp ha (outer_deriv F.trial ht)).comp s hα
  have hh := track_deriv F hs
  have he := ((Steps.turn_rate F hs).add hmain).add
    (((third_rate (track_pos F hs) hh (first_law F hs)).add
      (fourth_rate (track_pos F hs) hh (second_law F hs) p)).const_mul (3/25))
  unfold track at he
  rw [transfer ha] at he
  refine ⟨_,he,?_⟩
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (F.size hs).1,abs_div,
    abs_of_pos (by positivity : 0 < rho mass F.f (F.α s)^3)]
  have hd := data F hk hs
  have hx := correction F.trial.fast (extent F.trial ht) (velocity F hs)
    hd.first_bound hd.second_bound hd.second_diff hg
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (combined (scaled_torque F.trial hk ht) (calibrated F hs) hd.error hx)
    (by positivity)) (F.size hs).1

end Tidal.Shooting.Moments

end ThreeBody.Space
