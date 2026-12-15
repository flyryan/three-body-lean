module

public import ThreeBody.SpaceFlyoutStepsDirection

/-! # Clock estimates from the radial virial identity -/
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

/-- The change of physical time lies between 47 and 53 percent of the
change of regularized time between any two radial stationary points,
including a release or a collision. -/
theorem virial (ha : 0 ≤ a) (hb : a ≤ b) (hx : F.radial a = 0) (hy : F.radial b = 0) :
    F.α b-F.α a ∈ Icc (47/100*(b-a)) (53/100*(b-a)) := by
  have h (s : ℝ) (hs : 0 ≤ s) := mul_le_mul_of_nonneg_right
    (abs_le.mp (F.drive_band hs)).2 (F.size hs).1
  have j (s : ℝ) (hs : 0 ≤ s) := mul_le_mul_of_nonneg_right
    (abs_le.mp (F.drive_band hs)).1 (F.size hs).1
  have hc := increase (p₀:=fun u => 47*F.radial u+200*F.α u-94*u) hb (by
    intro u hu
    have hs := ha.trans hu.1
    have h₀ : HasDerivAt F.α (F.radius u) u := F.ray.rate u hs
    refine ⟨_,(((F.radial_rate hs).const_mul 47).add (h₀.const_mul 200)).sub
      ((hasDerivAt_id' u).const_mul 94),?_⟩
    have hj := j u hs
    unfold Sweep.drive at hj
    unfold Sweep.force
    linarith only [hj,(F.size hs).1])
  have hd := increase (p₀:=fun u => 106*u-(53*F.radial u+200*F.α u)) hb (by
    intro u hu
    have hs := ha.trans hu.1
    have h₀ : HasDerivAt F.α (F.radius u) u := F.ray.rate u hs
    refine ⟨_,((hasDerivAt_id' u).const_mul 106).sub
      (((F.radial_rate hs).const_mul 53).add (h₀.const_mul 200)),?_⟩
    have hj := h u hs
    unfold Sweep.drive at hj
    unfold Sweep.force
    linarith only [hj,(F.size hs).1])
  constructor <;> linarith only [hc,hd,hx,hy]

theorem frequency (n : ℕ) : F.tick (n+1) - F.tick n ∈ Icc (5/2:ℝ) 4 := by
  have h := F.travel (F.tick_nonneg n) (F.ticks (Nat.lt_succ_self n)).le
  rw [F.mark,F.mark,Sweep.phaseMark,Sweep.phaseMark] at h
  push_cast at h
  constructor <;> linarith only [h.1,h.2,pi_gt_three,pi_lt_d2]

lemma first (n : ℕ) : 5/4 ≤ F.tick n := by
  have h := F.travel le_rfl (F.tick_nonneg n)
  rw [F.angle_zero,F.mark,Sweep.phaseMark] at h
  linarith only [h.2,pi_gt_three,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Real.pi_pos.le)]

end Tidal.Shooting.Steps

end ThreeBody.Space
