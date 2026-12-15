module

public import ThreeBody.SpaceFlyoutMomentsCross

/-! # The two candidates and the two signed outer measurements -/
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

lemma signs : Slow.measure n (φ k) k ≤ 0 ∧ 0 < Slow.measure (n+1) (φ k) k := by
  have hu := (g.finite (n+1)).larger H.allowed (g.index _).1 H.after
  have hl := (g.finite n).growth (g.index _).1 H.allowed H.before
  constructor
  · linarith only [hl.1,(g.index n).2,H.before]
  exact (g.index (n+1)).2.symm.trans_lt hu

lemma choices (hc : Slot g k m) : m = n ∨ m = n+1 := by
  have hl : n ≤ m := by
    by_contra! hh
    exact (interlace g m).1.not_ge (hc.1.trans
      (H.before.trans (g.ordered.antitone (by omega))))
  have hu : m ≤ n+1 := by
    by_contra! hh
    cases m with
    | zero => omega
    | succ i =>
      exact H.after.not_ge (((hc.2 i rfl).trans (interlace g i).2.le).trans
        (g.ordered.antitone (by omega)))
  omega

lemma closest (ht : Hit S.f t) : t = S.date n ∨ t = S.date (n+1) := by
  obtain ⟨m,rfl,hm⟩ := ((report g S).exact t).mp ht
  rcases H.choices hm with rfl|rfl
  · exact Or.inl rfl
  exact Or.inr rfl

lemma tied (he : k ∈ range (cut g)) : k = cut g n := by
  obtain ⟨m,hm⟩ := he
  have H₁ : Slot g k m := by rw [←hm];exact (slot_at g m).mpr (Or.inl rfl)
  have H₂ : Slot g k (m+1) := by rw [←hm];exact (slot_at g m).mpr (Or.inr rfl)
  have hm₁ := H.choices H₁
  have hm₂ := H.choices H₂
  rw [←(show m = n by omega),hm]

lemma window : scale (φ k) (S.date n)*target (φ k) k ≤ 4585/10000 ∧
    4498/10000 < scale (φ k) (S.date (n+1))*target (φ k) k := by
  have hm := (at_pass S H.small n (Or.inr H.late)).2
  have ht := (at_pass S H.small (n+1) (Or.inr (by have := H.late; omega))).1
  have hl := scale_pos S.trial.fast (S.date_pos n).le
  have hu := scale_pos S.trial.fast (S.date_pos (n+1)).le
  constructor
  · linarith only [hm,mul_nonpos_of_nonneg_of_nonpos hl.le H.signs.1]
  linarith only [ht,mul_pos hu H.signs.2]

end Across

end Tidal.Shooting.Moments

end ThreeBody.Space
