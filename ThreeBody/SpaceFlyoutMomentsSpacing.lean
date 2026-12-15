module

public import ThreeBody.SpaceFlyoutMomentsSegment

/-! # Spacing between adjacent collision settings near the upper rectangle -/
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
lemma track_step (hk : |k| ≤ 1/100000) (hu : p ≤ 1000001/1000000) (n : ℕ) :
    track F (F.tick (n+1)) ≤ track F (F.tick n)+2 := by
  have ht := (F.ticks (Nat.lt_succ_self n)).le
  have hh := increase (p₀:=fun s => 11/10*F.α s - track F s) ht (by
    intro s hs
    have hx := (F.tick_nonneg n).trans hs.1
    have ha : HasDerivAt F.α (F.radius s) s := F.ray.rate s hx
    refine ⟨_,(ha.const_mul _).sub (track_deriv F hx),?_⟩
    rw [←sub_mul]
    exact mul_nonneg (by linarith only [(pace_control F hx).2,hu]) (F.size hx).1)
  have hp := (period F hk n).2
  unfold Sweep.date at hp
  linarith only [hh,hp]

open Tidal.Shooting.Steps
variable {g : Curve φ}

namespace Across
variable (H : Across g k n) (S : Sweep (φ k) k)
include H

lemma endpoints (hb : Band g k) :
    31057 ≤ track S (S.tick n) ∧ track S (S.tick (n+1)) ≤ 31303 := by
  have h₁ := Moments.before S H.small hb.speed hb.final.1 H.signs.1
  have h₂ := Moments.after S H.small hb.speed hb.final.2 H.signs.2
  have h₃ := track_step S H.small hb.speed n
  constructor <;> linarith only [h₁,h₂,h₃]

lemma differences :
    127/128*(g.contact n-g.contact (n+1)) ≤
      Slow.measure (n+1) (φ k) k-Slow.measure n (φ k) k ∧
    Slow.measure (n+1) (φ k) k-Slow.measure n (φ k) k ≤
      129/128*(g.contact n-g.contact (n+1)) := by
  have h₁ := (g.finite (n+1)).growth H.allowed (g.index _).1 H.after.le
  have h₂ := (g.finite n).growth (g.index _).1 H.allowed H.before
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,(g.index n).2,(g.index (n+1)).2]

theorem spacing (hb : Band g k) :
    4571/10^17 ≤ g.contact n-g.contact (n+1) ∧
    g.contact n-g.contact (n+1) ≤ 4758/10^17 := by
  obtain ⟨F⟩ := g.pull H.allowed
  obtain ⟨hl,hu⟩ := H.endpoints F hb
  obtain ⟨h₁,h₂⟩ := bracket_pulse F H.small (by norm_num) (by norm_num) hl hu
  have hh := period F H.small n
  obtain ⟨ha,hb⟩ := H.differences
  constructor <;> linarith only [ha,hb,h₁,h₂,hh.1,hh.2]

end Across

end Tidal.Shooting.Moments

end ThreeBody.Space
