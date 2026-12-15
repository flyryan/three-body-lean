module

public import ThreeBody.SpaceFlyoutPreciseTorque

/-! # Calibrating the feedback term in the angular momentum estimate -/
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
variable {u W j : ℝ}

def gauge (R u : ℝ) := (1-3/(cruise^2*R))*u/cruise

lemma late_speed (hu : 99/100 ≤ u) (hr : 30000 ≤ R)
    (he : |u^2-cruise^2-6/R| ≤ 13/10^8) :
    |u-cruise| ≤ 11/100000 ∧ u ≤ 1 := by
  have hp : 0 < R := by linarith only [hr]
  have hn : 6/R ≤ 1/5000 := by rw [div_le_iff₀ hp];linarith only [hr]
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  unfold cruise at *
  rw [abs_le]
  have hl : 0 < 6/R := by positivity
  have h₃ : 993871891/10^9 ≤ u :=
    le_of_sq_le_sq (by linarith only [h₁,hl]) (by linarith only [hu])
  have h₄ : u ≤ 994091891/10^9 := le_of_sq_le_sq (by linarith only [h₂,hn]) (by norm_num)
  exact ⟨⟨by linarith only [h₃],by linarith only [h₄]⟩,by linarith only [h₄]⟩

lemma polish (hu : 99/100 ≤ u) (hr : 30000 ≤ R)
    (he : |u^2-cruise^2-6/R| ≤ 13/10^8) :
    |gauge R u-1| ≤ 9/10^8 := by
  have hp : 0 < R := by linarith only [hr]
  let z := 3/(cruise^2*R)
  have h₀ : 0 < z := by have := cruise_pos; unfold z; positivity
  have hz : z ≤ 102/10^6 := by
    unfold z cruise
    rw [div_le_iff₀ (by positivity)]
    linarith only [hr]
  have hm : |(1-z)^2*(u^2-cruise^2-6/R)/cruise^2| ≤ 132/10^9 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (1-z)),abs_of_nonneg (sq_nonneg cruise)]
    have hc : (1-z)^2 ≤ 1 := by nlinarith only [hz,h₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hc he (abs_nonneg _) (by norm_num)) (sq_nonneg _)).trans
      (by norm_num [cruise])
  have hb : gauge R u^2-1 =
      (1-z)^2*(u^2-cruise^2-6/R)/cruise^2 + (2*z^3-3*z^2) := by
    have := cruise_pos
    unfold gauge z
    field_simp;ring
  have hy : |gauge R u^2-1| ≤ 17/10^8 := by
    rw [hb,abs_le]
    constructor <;> linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,
      pow_le_pow_left₀ h₀.le hz 3,pow_nonneg h₀.le 3,
      pow_le_pow_left₀ h₀.le hz 2,sq_nonneg z]
  have hq : 0 ≤ gauge R u := div_nonneg
    (mul_nonneg (show 0 ≤ 1-z by linarith only [hz]) (by linarith only [hu])) cruise_pos.le
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  exact ⟨le_of_sq_le_sq (by linarith only [(abs_le.mp hy).1]) hq,
    le_of_sq_le_sq (by linarith only [(abs_le.mp hy).2]) (by norm_num)⟩

lemma defect_bound (H : Limits r j d h a W) (hH : |h+2| ≤ 15/10^10) : |defect r j d h a W| ≤ 9/10^8 := by
  have hr := H.positive
  have ha : |6*r^2+5*r| ≤ 13 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [H.extent,pow_le_pow_left₀ hr H.extent 2]
  have hb : |5/4*h-2| ≤ 5 := by
    have hw := abs_le.mp H.drift
    rw [abs_le]
    constructor <;> linarith only [hw.1,hw.2]
  have h₁ := mul_le_mul hH ha (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hb H.j_square (sq_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left H.spin
      (by norm_num : (0:ℝ) ≤ 5/4)) H.torque (abs_nonneg _) (by norm_num))
    H.pair (abs_nonneg _) (by norm_num)
  have h₄ := mul_le_mul H.weight_bound H.effect (abs_nonneg _) (by norm_num)
  unfold defect
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  apply le_trans (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _))
  simp only [abs_mul,abs_of_nonneg (sq_nonneg j),abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
  linarith only [h₁,h₂,h₃,h₄]

end Tidal.Shooting.Precise

end ThreeBody.Space
