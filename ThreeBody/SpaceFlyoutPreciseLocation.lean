module

public import ThreeBody.SpaceFlyoutPreciseWindow

/-! # Absolute error bar for the spin on each pass -/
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
lemma gauge_bound (hr : 30000 ≤ R) :
    |-(9/10)*gauge R 1/R^3| ≤ 34/10^15 := by
  have hr' : 0 < R := by linarith
  have h := cruise_pos
  have hu : 0 ≤ gauge R 1 := by
    unfold gauge
    refine div_nonneg (mul_nonneg (sub_nonneg.mpr ?_) zero_le_one) h.le
    rw [div_le_iff₀ (by positivity)]
    unfold cruise
    linarith only [hr]
  have hy : gauge R 1 ≤ 101/100 := by
    unfold gauge
    rw [div_le_iff₀ h]
    have ht : 0 ≤ 3/(cruise^2*R) := by positivity
    unfold cruise at *
    linarith only [ht]
  rw [abs_div,abs_of_pos (by positivity : 0 < R^3),abs_mul,abs_of_nonneg hu,
    abs_of_neg (by norm_num : -(9/10:ℝ) < 0),div_le_iff₀ (by positivity)]
  linarith only [hy,pow_le_pow_left₀ (by norm_num) hr 3]

lemma reserve_increment (ha : 30000 ≤ a) (hb : a ≤ b) :
    |reserve b - reserve a| ≤ 34/10^15*(b-a) := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (f:=reserve)
    (f':=fun s => -(9/10)*gauge s 1/s^3) (C:=34/10^15) (a:=a) (b:=b)
    (fun u hu => (reserve_rate (Z:=fun x => x)
      (show 0 < u by linarith only [ha,hu.1]) (hasDerivAt_id' u)).hasDerivWithinAt)
    (fun u hu => (Real.norm_eq_abs _).trans_le (gauge_bound (ha.trans hu.1)))
    _ (right_mem_Icc.mpr hb)
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb)] using he

lemma reserve_error (ha : 30000 ≤ a-6/1000) (hb : |b-a| ≤ 6/1000) :
    |reserve b - reserve a| ≤ 21/10^17 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rcases le_total a b with h|h
  · linarith only [hu,reserve_increment (by linarith only [ha] : 30000 ≤ a) h]
  rw [abs_sub_comm]
  linarith only [hl,reserve_increment (by linarith only [ha,hl] : 30000 ≤ b) h]

include F in
theorem spin_location (H : Focus p k) (h : district n) :
    |target p k - measure n p k - reserve (center n)| ≤ 40/10^17 := by
  have hr := locate F H h
  have hl := district_lower h
  have hb : 30000 ≤ Moments.track F (F.tick n) := by linarith only [hl,(abs_le.mp hr).1]
  have hs := abs_le.mp (measure_error F H hb)
  have ht := abs_le.mp (reserve_error hl hr)
  rw [abs_le]
  constructor <;> linarith only [hs.1,hs.2,ht.1,ht.2]

end Tidal.Shooting.Precise

end ThreeBody.Space
