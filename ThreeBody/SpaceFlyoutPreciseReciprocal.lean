module

public import ThreeBody.SpaceFlyoutPreciseCruise

/-! # Polynomial upper and lower clocks for the escape distance -/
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
def slopeLo : ℝ := 100605445/10^8
def slopeHi : ℝ := 100605464/10^8
def bend : ℝ := 30548215/10^7
def fall (a c r : ℝ) := a - bend * r + c * r^2

lemma reciprocal_bounds (hr : 0 ≤ r) (hr' : r ≤ 1/500) (hh : 0 ≤ h)
    (hc : |h^2-cruise^2-6*r| ≤ 13/10^8) :
    fall slopeLo (27/2) r * h ≤ 1 ∧
    1 ≤ fall slopeHi (71/5) r * h := by
  have hx : h^2 ≤ 988000131/10^9 + 6*r := by
    have hl := (abs_le.mp hc).2
    rw [cruise] at hl
    linarith only [hl]
  have hy : 987999869/10^9 + 6*r ≤ h^2 := by
    have hl := (abs_le.mp hc).1
    rw [cruise] at hl
    linarith only [hl]
  have h₅ : r^5 ≤ 1/500^3*r^2 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hr' 3) (sq_nonneg r)]
  have h₃ : r^3 ≤ 1/500*r^2 := by
    linarith only [mul_le_mul_of_nonneg_right hr' (sq_nonneg r)]
  have h₄ : r^4 ≤ 1/500*r^3 := by
    linarith only [mul_le_mul_of_nonneg_right hr' (pow_nonneg hr 3)]
  constructor
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
    unfold fall slopeLo bend
    linarith only [hr,h₃,h₅,sq_nonneg r,pow_nonneg hr 4]
  have hp : 0 ≤ fall slopeHi (71/5) r := by
    unfold fall slopeHi bend
    linarith only [hr',sq_nonneg r]
  apply le_of_sq_le_sq _ (mul_nonneg hp hh)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
  unfold fall slopeHi bend
  linarith only [hr,h₄,pow_nonneg hr 5,pow_nonneg hr 3,sq_nonneg r]

lemma clock_guard (hk : |k| ≤ 1/100000) (hp : p ≤ 1+3/10^10) (hs : 0 ≤ s) :
    fall slopeLo (27/2) (1/Moments.track F s) * radialSpeed mass F.f (F.α s) ≤ 1 ∧
    1 ≤ fall slopeHi (71/5) (1/Moments.track F s) * radialSpeed mass F.f (F.α s) := by
  have h := track_pos F hs
  apply reciprocal_bounds (r:=1/Moments.track F s) (h:=radialSpeed mass F.f (F.α s))
    (by positivity)
    (one_div_le_one_div_of_le (by norm_num) (extent F.trial (F.ray.nonneg hs)))
    (by linarith only [(pace_control F hs).1,F.trial.fast])
  rw [←mul_div_assoc,mul_one]
  exact cruise_law F hk hp hs

end Tidal.Shooting.Precise

end ThreeBody.Space
