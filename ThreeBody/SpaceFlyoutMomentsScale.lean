module

public import ThreeBody.SpaceFlyoutMomentsSlots

/-! # The location scale of the sign change and of every closest instant -/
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
open Tidal.Shooting.Steps
variable {g : Curve φ}

namespace Across
variable (H : Across g k n) (S : Sweep (φ k) k)
include H

lemma places :
    scale (φ k) (S.date n)*(k-g.tuned) ≤ 4622/10000 ∧
    4463/10000 < scale (φ k) (S.date (n+1))*(k-g.tuned) := by
  obtain ⟨hl,hu⟩ := H.window S
  have h₁ := mul_le_mul_of_nonneg_left H.limits.1 (scale_pos S.trial.fast (S.date_pos n).le).le
  have h₂ := mul_le_mul_of_nonneg_left H.limits.2
    (scale_pos S.trial.fast (S.date_pos (n+1)).le).le
  constructor <;> linarith only [hl,hu,h₁,h₂]

lemma location :
    439/1000 ≤ span (φ k) (S.date n)^2*(φ k*(k-g.tuned)) ∧
    span (φ k) (S.date n)^2*(φ k*(k-g.tuned)) ≤ 4622/10000 := by
  obtain ⟨hl,hu⟩ := H.places S
  have hx := pow_le_pow_left₀ (span_pos S.trial.fast (S.date_pos (n+1)).le).le
    (span_step S H.small H.late) 2
  have hy := mul_pos (zero_lt_one.trans_le S.trial.fast) (sub_pos.mpr H.right)
  unfold scale at hl hu
  constructor <;> linarith only [hl,hu,mul_le_mul_of_nonneg_right hx hy.le]

lemma on_clock (ht : Hit S.f t) :
    S.date n ≤ t ∧ t ≤ S.date (n+1) := by
  have hh := (period S H.small n).1
  rcases H.closest S ht with rfl|rfl <;> constructor <;> linarith only [hh]

theorem time (ht : Hit S.f t) :
    202 ≤ t ∧
    scale (φ k) (t-1571/1000)*(k-g.tuned) ≤ 4622/10000 ∧
    4463/10000 < scale (φ k) (t+1571/1000)*(k-g.tuned) := by
  obtain ⟨hl,hu⟩ := H.on_clock S ht
  have hw := (late_date S H.small H.late).trans hl
  have hd := (period S H.small n).2
  have hp := (zero_lt_one.trans_le S.trial.fast).le
  have he := (sub_pos.mpr H.right).le
  have hh (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
      scale (φ k) a*(k-g.tuned) ≤ scale (φ k) b*(k-g.tuned) := by
    unfold scale span
    gcongr
  exact ⟨hw,(hh _ _ (by linarith only [hw]) (by linarith only [hd,hu])).trans (H.places S).1,
    (H.places S).2.trans_le (hh _ _ (S.date_pos _).le (by linarith only [hd,hl]))⟩

end Across

end Tidal.Shooting.Moments

end ThreeBody.Space
