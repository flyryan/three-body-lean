module

public import ThreeBody.SpaceFlyoutMomentsBox

/-! # A finite time interval for the nearest encounter in the calibrated band -/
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
lemma above_time (hu : p ≤ 1000001/1000000) (hs : 0 ≤ s) (hr : track F s < 31301) :
    F.α s < 30976 := by
  by_cases he : 30000 ≤ track F s
  · linarith only [hr,(log_comparison F hu hs).1,log_lower he]
  have hl := mul_le_mul_of_nonneg_right F.trial.fast (F.ray.nonneg hs)
  linarith only [hl,(track_order F hs).1,he]

lemma below_time (hu : p ≤ 1000001/1000000) (hs : 0 ≤ s) (hr : 31059 < track F s) :
    307308/10 < F.α s := by
  by_cases he : track F s ≤ 31750
  · linarith only [hr,(log_comparison F hu hs).2,log_upper (track_pos F hs) he]
  have hl := mul_le_mul_of_nonneg_right hu (F.ray.nonneg hs)
  linarith only [hl,(track_order F hs).2,he]

open Tidal.Shooting.Steps
variable {g : Curve φ}

namespace Across
variable (H : Across g k n) (S : Sweep (φ k) k)
include H

theorem pin (hu : φ k ≤ 1000001/1000000)
    (hl : 4622/10^13 < target (φ k) k) (hh : target (φ k) k < 4691/10^13)
    (ht : Hit S.f t) :
    30729 < t ∧ t < 30978 := by
  have h₁ : S.date n < 30976 :=
    above_time S hu (S.tick_nonneg n) (Moments.before S H.small hu hl H.signs.1)
  have h₂ : 307308/10 < S.date (n+1) :=
    below_time S hu (S.tick_nonneg (n+1)) (Moments.after S H.small hu hh H.signs.2)
  have h₃ := (period S H.small n).2
  obtain ⟨ha,hb⟩ := H.on_clock S ht
  constructor <;> linarith only [ha,hb,h₁,h₂,h₃]

theorem number (hu : φ k ≤ 1000001/1000000)
    (hl : 4622/10^13 < target (φ k) k) (hh : target (φ k) k < 4691/10^13)
    (ht : Hit S.f t) :
    ∃ i : ℕ, t = S.date i ∧ 19563 ≤ i ∧ i ≤ 19720 := by
  obtain ⟨h₁,h₂⟩ := H.pin S hu hl hh ht
  obtain ⟨i,rfl,_⟩ := ((report g S).exact t).mp ht
  have h := calendar S H.small i
  have h₃ : (19562:ℝ) < i := by linarith only [h₁,h.2]
  have h₄ : (i:ℝ) < 19721 := by linarith only [h₂,h.1]
  refine ⟨i,rfl,?_⟩
  have hi : 19562 < i := by exact_mod_cast h₃
  have hj : i < 19721 := by exact_mod_cast h₄
  omega

end Across

end Tidal.Shooting.Moments

end ThreeBody.Space
