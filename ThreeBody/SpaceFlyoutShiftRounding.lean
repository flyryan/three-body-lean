module

public import ThreeBody.SpaceFlyoutShiftDistance

/-! # Absolute error control for every finite or limiting closest pass -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Depth Depth.Pass
variable {φ : ℝ → ℝ} {δ : ℝ}

theorem root_reading (i : Pass) (F : Sweep (φ k) k) :
    |i.map φ k| = 2 * √(i.distance F) := by
  rw [i.distance_eq F,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rw [show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  unfold Pass.map
  ring

/-- This estimate is simultaneous over all indices, including one at which
one of the motions has an exact contact. -/
theorem rounding (i : Pass) (g : Curve φ) (F : Sweep (φ a) a) (G : Sweep (φ b) b) :
    |√(i.distance F)-√(i.distance G)| ≤ 63/125*|a-b| := by
  have hs := i.secant g F.trial.small G.trial.small
  have hu : |i.map φ a-i.map φ b| ≤ 126/125*|a-b| := by
    linarith only [hs,abs_sub_abs_le_abs_sub (i.map φ a-i.map φ b) (a-b)]
  have hr := (abs_abs_sub_abs_le_abs_sub (i.map φ a) (i.map φ b)).trans hu
  rw [root_reading i F,root_reading i G,←mul_sub,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hr
  linarith only [hr]

theorem rounding_sq (i : Pass) (g : Curve φ) (F : Sweep (φ a) a) (G : Sweep (φ b) b)
    (h : i.distance F = r) (hδ : |a-b| ≤ δ) :
    |i.distance G-r| ≤ (63/125*δ)*(2*√r+63/125*δ) := by
  have hu := (rounding i g F G).trans (mul_le_mul_of_nonneg_left hδ (by norm_num))
  rw [h,abs_sub_comm] at hu
  have hr : 0 ≤ r := by rw [←h,i.distance_eq F]; positivity
  have hs : 0 ≤ i.distance G := by rw [i.distance_eq G]; positivity
  have he := mul_le_mul hu
    (show √(i.distance G) + √r ≤ 2*√r+63/125*δ by linarith only [(abs_le.mp hu).2])
    (by positivity) ((abs_nonneg _).trans hu)
  rw [←abs_of_nonneg (show 0 ≤ √(i.distance G) + √r by positivity), ←abs_mul,
    mul_comm (_-_) (_+_),←sq_sub_sq,Real.sq_sqrt hr,Real.sq_sqrt hs] at he
  exact he

end Tidal.Shooting.Shift

end ThreeBody.Space
