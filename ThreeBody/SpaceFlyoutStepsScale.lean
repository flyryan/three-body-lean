module

public import ThreeBody.SpaceFlyoutStepsClock

/-! # A common denominator throughout each revolution -/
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

def weight (n : ℕ) := 500+p*F.date n

lemma weight_pos (n : ℕ) : 0 < weight F n := F.trial.scale_pos (F.date_pos n).le

lemma time_bounds (n : ℕ) :
    47/80 ≤ F.date n ∧ F.date (n+1) ≤ F.date n + 53/25 := by
  have hu := (virial F le_rfl (F.tick_nonneg n) F.start.2 (F.v_zero n)).1
  rw [F.ray.start] at hu
  have hv := (virial F (F.tick_nonneg n) (F.ticks (Nat.lt_succ_self n)).le
    (F.v_zero n) (F.v_zero (n+1))).2
  unfold Sweep.date
  exact ⟨by linarith only [first F n,hu],by linarith only [hv,(frequency F n).2]⟩

lemma control (hs : s ∈ Icc (F.tick n) (F.tick (n+1))) :
    49/50*weight F n ≤ clearance mass 2 F.f (F.α s) ∧
      500+p*F.α s ≤ 5*weight F n := by
  have hb : 0 ≤ s := (F.tick_nonneg n).trans hs.1
  have hp := zero_lt_one.trans_le F.trial.fast
  have hlo : F.date n ≤ F.α s :=
    F.ray.increasing.monotoneOn (F.tick_nonneg n) hb hs.1
  have hhi : F.α s ≤ F.date (n+1) :=
    F.ray.increasing.monotoneOn hb (F.tick_nonneg _) hs.2
  have ht := F.ray.nonneg hb
  unfold weight
  constructor
  · linarith only [F.trial.widening ht,mul_le_mul_of_nonneg_left hlo hp.le,
      mul_le_mul_of_nonneg_right (fast_pace F.trial.fast) ht,mul_nonneg hp.le ht]
  have h : F.α s ≤ 5*F.date n := by
    linarith only [hhi,(time_bounds F n).1,(time_bounds F n).2]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

lemma torque_size (ht : 0 ≤ t) :
    |drive (F.f t)| ≤ 2*lengthAt F.f t^2/clearance mass 2 F.f t^3 := by
  have hv := BoundedPair.torque_bound mass (F.trial.tail.positive ht)
    (F.trial.tail.clear ht) (show Detection.innerRadius (F.f t) ≤ lengthAt F.f t from le_rfl)
  exact ((Shooting.component _ 2).trans hv).trans (by
    change 2*(1*1)*lengthAt F.f t^2/_ ≤ _
    norm_num)

end Tidal.Shooting.Steps

end ThreeBody.Space
