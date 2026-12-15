module

public import ThreeBody.SpaceFlyoutPreciseDrift

/-! # Recovering a pass from the limiting angular momentum -/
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
lemma finite_drift (H : Focus p k) (hs : 0 ≤ s) (ht : s ≤ t)
    (hb : 30000 ≤ Moments.track F s) :
    |corrected F t-corrected F s| ≤ 16/10^8 / Moments.track F s^2 := by
  let W := fun u => 16/10^8 / Moments.track F u^2
  have hh : ‖corrected F t-corrected F s‖ ≤ W s - W t := by
    apply displacement ht
    intro u hu
    have hx := hs.trans hu.1
    have hz := track_pos F hx
    have hr := (F.size hx).1
    obtain ⟨w,hw,hw'⟩ := flux_cost F H hx (hb.trans (track_grows F hs hu.1))
    refine ⟨_,_,hw,(hasDerivAt_const u (16/10^8:ℝ)).div
      ((track_deriv F hx).pow 2) (pow_ne_zero _ hz.ne'),hw'.trans ?_⟩
    have hl : 31/32 ≤ radialSpeed mass F.f (F.α u) := by
      linarith only [(pace_control F hx).1,F.trial.fast]
    field_simp
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg hr hz.le)]
  rw [Real.norm_eq_abs] at hh
  exact hh.trans (sub_le_self _ (by unfold W;positivity))

theorem permanent_drift (H : Focus p k) (hs : 0 ≤ s) (hb : 30000 ≤ Moments.track F s) :
    |target p k-corrected F s| ≤ 16/10^8 / Moments.track F s^2 := by
  apply le_of_tendsto ((corrected_limit F H.initial).sub_const (corrected F s)).abs
  exact (eventually_ge_atTop s).mono fun _ ht => finite_drift F H hs ht hb

lemma second_residue (hr : 30000 ≤ R) (hb : |b| ≤ 1) :
    |3/25*(0/R^3 + 3*cruise*b/R^4)| ≤ 1/10^9/R^2 := by
  have hp : 0 < R := by linarith only [hr]
  have hv := cruise_pos
  have hm := mul_le_of_le_one_right (show 0 ≤ 3*cruise by positivity) hb
  have hn : cruise ≤ 1 := by norm_num [cruise]
  rw [zero_div,zero_add,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/25),
    abs_div,abs_mul,abs_of_pos (by positivity : (0:ℝ)<3*cruise),abs_of_pos (pow_pos hp 4)]
  field_simp
  linarith only [hm,hn,pow_le_pow_left₀ (by norm_num) hr 2]

theorem pass_error (H : Focus p k) (hs : 0 ≤ s) (hz : F.radial s = 0)
    (hb : 30000 ≤ Moments.track F s) :
    |target p k-F.spin s-reserve (Moments.track F s)| ≤ 17/10^8/Moments.track F s^2 := by
  have he := permanent_drift F H hs hb
  have hz' : A F.f (F.α s) = 0 := by
    change Kick.weight _ _ * F.radial s = 0
    rw [hz,mul_zero]
  rw [corrected,hz'] at he
  have hi := second_residue hb (b:=B₂ F.f (F.α s)) (data F H.initial hs).second_bound
  have boot (a b c d : ℝ) (he : |a-(b+c+d)| ≤ 16/10^8/Moments.track F s^2)
      (hi : |d| ≤ 1/10^9/Moments.track F s^2) :
      |a-b-c| ≤ 17/10^8/Moments.track F s^2 := by
    rw [show a-b-c = a-(b+c+d)+d by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add he hi).trans
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact boot _ _ _ _ he hi

theorem measure_error (H : Focus p k) (hb : 30000 ≤ Moments.track F (F.tick n)) :
    |target p k-measure n p k-reserve (Moments.track F (F.tick n))| ≤ 19/10^17 := by
  rw [F.measure_eq n]
  apply (pass_error F H (F.tick_nonneg n) (F.v_zero n) hb).trans
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (pow_le_pow_left₀ (by norm_num) hb 2)).trans (by norm_num)

end Tidal.Shooting.Precise

end ThreeBody.Space
