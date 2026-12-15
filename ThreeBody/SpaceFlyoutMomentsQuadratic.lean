module

public import ThreeBody.SpaceFlyoutMomentsScale

/-! # Two-sided control of the deepest encounter in clock units -/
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

lemma depth_scale {Y : ℝ} (j : ℕ) :
    (Y^3*Slow.measure j p k)^2/4 ≤ Y^6*lengthAt F.f (F.date j) ∧
    Y^6*lengthAt F.f (F.date j) ≤ 251/1000*(Y^3*Slow.measure j p k)^2 := by
  rw [F.measure_eq]
  have hh : 0 ≤ Y^6 := by positivity
  constructor <;> linarith only [mul_le_mul_of_nonneg_left (F.peri j).range.1 hh,
    mul_le_mul_of_nonneg_left (F.peri j).range.2 hh]

namespace Across
variable (H : Across g k n) (S : Sweep (φ k) k)
include H

lemma small_turn :
    ∃ m, (m = n ∨ m = n+1) ∧
      |span (φ k) (S.date n)^3*Slow.measure m (φ k) k| ≤ 1441/2000 := by
  have hw := pow_nonneg (span_pos S.trial.fast (S.date_pos n).le).le 3
  have h₁ := mul_nonpos_of_nonneg_of_nonpos hw H.signs.1
  have h₂ := mul_nonneg hw H.signs.2.le
  have h₃ := (swing S H.small H.late).2
  by_cases he : -(1441/2000) ≤ span (φ k) (S.date n)^3*Slow.measure n (φ k) k
  · exact ⟨n,Or.inl rfl,abs_le.mpr ⟨he,h₁.trans (by norm_num)⟩⟩
  exact ⟨n+1,Or.inr rfl,abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₃,he]⟩⟩

lemma large_turn :
    ∃ m, (m = n ∨ m = n+1) ∧
      1379/2000 ≤ |span (φ k) (S.date n)^3*Slow.measure m (φ k) k| := by
  have h₃ := (swing S H.small H.late).1
  by_cases he : span (φ k) (S.date n)^3*Slow.measure n (φ k) k ≤ -(1379/2000)
  · exact ⟨n,Or.inl rfl,le_trans (by linarith only [he]) (neg_le_abs _)⟩
  exact ⟨n+1,Or.inr rfl,le_trans (by linarith only [he,h₃]) (le_abs_self _)⟩

lemma deepest : span (φ k) (S.date n)^6*minimum S.f ≤ 131/1000 := by
  obtain ⟨m,_,h⟩ := H.small_turn S
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hh
  apply (mul_le_mul_of_nonneg_left (le_time S.f (S.date_pos m).le)
    (show 0 ≤ span (φ k) (S.date n)^6 by positivity)).trans
  exact (depth_scale S m).2.trans (by linarith only [hh])

lemma shared (he : k ∈ range (cut g)) :
    1188/10000 ≤ span (φ k) (S.date n)^6*minimum S.f := by
  obtain ⟨m,hm,h⟩ := H.large_turn S
  have heq : Hit S.f (S.date m) := ((report g S).switches n (H.tied he) _).mpr
    (hm.imp (congrArg S.date) (congrArg S.date))
  have hh := pow_le_pow_left₀ (by norm_num) h 2
  rw [sq_abs] at hh
  rw [←heq.2]
  exact le_trans (by linarith only [hh]) (depth_scale S m).1

end Across

end Tidal.Shooting.Moments

end ThreeBody.Space
