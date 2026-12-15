module

public import ThreeBody.SpaceFlyoutMomentsTrack

/-! # Certified remainder of the angular impulse expansion -/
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
variable {γ : ℝ}

lemma interval (hk : |k| ≤ 1/100000) (hs : 0 ≤ s) (ht : s ≤ t)
    (hg : 0 < γ) (hb : p ≤ γ*track F s) :
    |compound F t-compound F s| ≤ budget γ/((99/50*p)*track F s^2) := by
  let b := 99/50*p
  let W := fun z => budget γ/(b*track F z^2)
  have hp := zero_lt_one.trans_le F.trial.fast
  have hpos : 0 < b := by unfold b; positivity
  have hcost := budget_pos γ
  have hh : ‖compound F t-compound F s‖ ≤ W s - W t := by
    apply displacement ht
    intro u hu
    have hx := hs.trans hu.1
    have hz := track_pos F hx
    have hr := (F.size hx).1
    obtain ⟨w,hw,hw'⟩ := residual F hk hx (hb.trans
      (mul_le_mul_of_nonneg_left (track_grows F hs hu.1) hg.le))
    refine ⟨_,_,hw,(hasDerivAt_const u (budget γ)).div
      (((track_deriv F hx).pow 2).const_mul b)
      (mul_ne_zero hpos.ne' (pow_ne_zero _ hz.ne')),hw'.trans ?_⟩
    field_simp
    have hl := Shift.Cost.lower F.trial (F.ray.nonneg hx)
    unfold b
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hl
      (show 0 ≤ F.radius u*budget γ*track F u by positivity)]
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (sub_le_self _ (by
    have := track_pos F (hs.trans ht)
    unfold W
    positivity))

/-- A two-sided prediction of the final spin from any current state. -/
theorem remainder (hk : |k| ≤ 1/100000) (hs : 0 ≤ s)
    (hg : 0 < γ) (hb : p ≤ γ*track F s) :
    |target p k-compound F s| ≤ budget γ/((99/50*p)*track F s^2) := by
  apply le_of_tendsto ((compound_limit F hk).sub_const (compound F s)).abs
  exact (eventually_ge_atTop s).mono fun _ ht => interval F hk hs ht hg hb

end Tidal.Shooting.Moments

end ThreeBody.Space
