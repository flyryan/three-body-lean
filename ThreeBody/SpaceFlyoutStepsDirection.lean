module

public import ThreeBody.SpaceFlyoutShiftCost
public import ThreeBody.SpaceFlyoutPeriBranches

/-! # A relative orientation bound over the long part of every pass -/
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
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

lemma narrow (ht : 0 ≤ t) (hr : 1/100 ≤ lengthAt F.f t) :
    ‖pair (F.f t) - lengthAt F.f t • base‖ ≤ lengthAt F.f t / 8 := by
  have ha : 0 ≤ lengthAt F.f t := norm_nonneg _
  have hi := F.trial.oval ht
  have hb : ‖impulse F.f t‖ ≤ 20*lengthAt F.f t := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hi,sq_nonneg (lengthAt F.f t),mul_le_mul_of_nonneg_right hr ha]
  rw [impulse,norm_smul_of_nonneg ha] at hb
  have hx := F.trial.leg.vector_dist (t:=t) ht
  rw [F.trial.norm_spin ht,show gm mass = 2 by norm_num [gm,mass]] at hx
  rw [show pair (F.f t) - lengthAt F.f t • base =
    (pair (F.f t) + lengthAt F.f t • lenz mass F.f t) -
      lengthAt F.f t • (lenz mass F.f t + base) by rw [smul_add]; abel]
  apply (norm_sub_le _ _).trans
  rw [hx,norm_smul_of_nonneg ha]
  have h := mul_le_mul hb (F.trial.small_spin ht) (abs_nonneg _) (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left (F.trial.eccentric ht) ha,ha]

lemma size_control (ht : 0 ≤ t) :
    500 ≤ size (F.f t) ∧ size (F.f t) ≤ (51/50)*(500+p*t) := by
  have hp := zero_lt_one.trans_le F.trial.fast
  have hs := F.trial.scale_pos ht
  constructor
  · change 500 ≤ ‖jacobi mass F.f t‖
    exact le_trans (le_add_of_nonneg_right (by positivity)) (F.duration ht).2.2.2
  change ‖jacobi mass F.f t‖ ≤ _
  have hi := norm_le_norm_sub_add (jacobi mass F.f t) ((500+p*t) • axis)
  rw [norm_smul_of_nonneg hs.le, axis_norm,mul_one] at hi
  linarith only [hi,F.trial.outer_direction ht,hs]

end Tidal.Shooting.Steps

end ThreeBody.Space
