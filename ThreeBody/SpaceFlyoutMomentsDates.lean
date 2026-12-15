module

public import ThreeBody.SpaceFlyoutMomentsAngle

/-! # Physical dates and durations to twelve millionths per cycle -/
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
theorem period (hk : |k| ≤ 1/100000) (n : ℕ) :
    F.date (n+1)-F.date n ∈ Icc (1570785/1000000) (1570808/1000000) := by
  have h := elapsed F hk (F.tick_nonneg n) (F.ticks (Nat.lt_succ_self n)).le
    (F.v_zero n) (F.v_zero (n+1))
  rw [F.mark,F.mark,Sweep.phaseMark,Sweep.phaseMark] at h
  push_cast at h
  unfold Sweep.date
  constructor <;> linarith only [h.1,h.2,pi_gt_d6,pi_lt_d6]

theorem calendar (hk : |k| ≤ 1/100000) (n : ℕ) :
    F.date n ∈ Icc (1570785/1000000*((n:ℝ)+1/2)) (1570808/1000000*((n:ℝ)+1/2)) := by
  have h := elapsed F hk le_rfl (F.tick_nonneg n) F.start.2 (F.v_zero n)
  rw [F.mark,F.angle_zero,Sweep.phaseMark,F.ray.start] at h
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  unfold Sweep.date
  constructor <;> linarith only [h.1,h.2,pi_gt_d6,pi_lt_d6,hn,
    mul_le_mul_of_nonneg_left pi_gt_d6.le hn,mul_le_mul_of_nonneg_left pi_lt_d6.le hn]

end Tidal.Shooting.Moments

end ThreeBody.Space
