module

public import ThreeBody.SpaceFlyoutShiftRounding

/-! # Rounding tolerance in the launch coordinate -/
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

lemma rounding_relative (i : Pass) (g : Curve φ) (F : Sweep (φ a) a) (G : Sweep (φ b) b)
    (h : i.distance F = r) (hδ : 10000 * (a-b)^2 ≤ r) :
    |i.distance G-r| ≤ 11/1000*r := by
  have hr : 0 ≤ r := by rw [←h,i.distance_eq F]; positivity
  have hδ' : |a-b| ≤ √r/100 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,div_pow,Real.sq_sqrt hr]
    linarith only [hδ]
  refine (rounding_sq i g F G h hδ').trans ?_
  nlinarith only [Real.sq_sqrt hr, hr]

lemma preserve_side (i : Pass) (g : Curve φ) (F : Sweep (φ a) a) (G : Sweep (φ b) b)
    (hl : a < i.center g) (h : i.distance F = r) (hδ : 10000 * (a-b)^2 ≤ r) :
    b < i.center g := by
  by_contra! hh
  have hm := (i.strict g) (abs_le.mp F.trial.small) (abs_le.mp (i.center_in g)) hl
  rw [i.center_zero g] at hm
  have hb := (i.strict g).monotoneOn (abs_le.mp (i.center_in g)) (abs_le.mp G.trial.small) hh
  rw [i.center_zero g] at hb
  have hr := (i.slope g G.trial.small F.trial.small (hl.le.trans hh)).2
  have hu : i.map φ a ^ 2 = 4*r := by rw [←h,i.distance_eq F,Pass.map]; ring
  have hv : 0 < b-a := sub_pos.mpr (hl.trans_le hh)
  have hi := pow_le_pow_left₀ (neg_pos.mpr hm).le
    (show -i.map φ a ≤ 126/125*(b-a) by linarith only [hb,hr]) 2
  nlinarith only [hi,hu,hδ,sq_pos_of_pos hv]

lemma permitted (F : Sweep (φ a) a) (hr : final.distance F ≤ (Shift.maximum:ℝ))
    (hδ : 10000*(a-b)^2 ≤ final.distance F) : |b| ≤ 1/100 := by
  have ha := small_launch F hr
  norm_num [Shift.maximum] at hr
  have hh : |a-b| ≤ 1/100000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs]
    linarith only [hr,hδ]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hh).1,(abs_le.mp hh).2]

end Tidal.Shooting.Shift

end ThreeBody.Space
