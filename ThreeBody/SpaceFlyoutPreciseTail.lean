module

public import ThreeBody.SpaceFlyoutPreciseCalibration

/-! # A terminal torque formula in the outward-distance variable -/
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
variable {u W : ℝ}

def reserve (R : ℝ) := 9/20/cruise*((1-(2/cruise^2)/R)/R^2)
def slip (R u r W a b d c : ℝ) :=
  (W*R^3-36/25*r^2)-9/10*(gauge R u-1)+3/25*(c+adjustment cruise R u a b d)

lemma reserve_rate {Z : ℝ → ℝ} (hr : 0 < Z t) (hd : HasDerivAt Z u t) :
    HasDerivAt (fun s => reserve (Z s)) (-(9/10)*gauge (Z t) u/(Z t)^3) t := by
  have hp := cruise_pos
  have ha := (hasDerivAt_const t 1).sub ((hasDerivAt_const t (2/cruise^2)).div hd hr.ne')
  convert! (ha.div (hd.pow 2) (pow_ne_zero _ hr.ne')).const_mul (9/20/cruise) using 1
  simp only [gauge,Pi.pow_apply,Pi.sub_apply,Pi.div_apply]
  field_simp
  ring

lemma regroup (hR : 0 < R) :
    r*W + (-(9/10)*gauge R u/R^3)*r +
      3/25*((r*(15/2-12*r^2+c) - 3*(u*r)*a/R)/R^3 +
      (3*cruise*(r*d)/R-12*cruise*(u*r)*b/R^2)/R^3) =
    r*(slip R u r W a b d c / R^3) := by
  unfold slip adjustment
  field_simp
  ring

lemma drag (hr : 30000 ≤ R) (h₀ : 99/100 ≤ u)
    (he : |u^2-cruise^2-6/R| ≤ 13/10^8)
    (ha : |a| ≤ 3) (hb : |b| ≤ 1) (hd : |d-a| ≤ 1/5000000000) :
    |adjustment cruise R u a b d| ≤ 5/10^8 := by
  obtain ⟨hu,hc⟩ := late_speed h₀ hr he
  have hv := cruise_pos
  have hw : cruise ≤ 1 := by norm_num [cruise]
  have ht : 0 < R := by linarith
  have hz : 0 ≤ u := by linarith
  have h₁ : |3*(u-cruise)*a/R| ≤ 33/10^9 := by
    rw [abs_div,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos (by norm_num : (0:ℝ)<3),
      div_le_iff₀ ht]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤3))
      ha (abs_nonneg _) (by norm_num),hr]
  have h₂ : |3*cruise*(d-a)/R| ≤ 1/10^12 := by
    rw [abs_div,abs_mul,abs_of_pos ht,abs_of_pos (by positivity : (0:ℝ)<3*cruise),div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*cruise by positivity),hr,hw]
  have h₃ : |12*cruise*u*b/R^2| ≤ 14/10^9 := by
    rw [abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 12*cruise*u),
      abs_of_nonneg (sq_nonneg R),div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 12*cruise*u by positivity),
      mul_le_mul hw hc hz (by norm_num),pow_le_pow_left₀ (by norm_num) hr 2]
  rw [adjustment,sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  apply (add_le_add (abs_add_le _ _) h₃).trans
  rw [abs_neg]
  linarith only [h₁,h₂]

lemma drift_cost (hu : |W*R^3-36/25*r^2| ≤ 21/10^8)
    (hv : |gauge R u - 1| ≤ 9/10^8) (hc : |c| ≤ 9/10^8)
    (ha : |adjustment cruise R u a b d| ≤ 5/10^8) :
    |slip R u r W a b d c| ≤ 31/10^8 := by
  rw [slip,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  obtain ⟨h₃,h₄⟩ := abs_le.mp hv
  obtain ⟨h₅,h₆⟩ := abs_le.mp hc
  obtain ⟨h₇,h₈⟩ := abs_le.mp ha
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end Tidal.Shooting.Precise

end ThreeBody.Space
