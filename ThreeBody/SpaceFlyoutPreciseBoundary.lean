module

public import ThreeBody.SpaceFlyoutPreciseScore

/-! # Ruling out the two outer pass indices for global minima -/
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
open _root_.ThreeBody.Space.Tidal.Shooting.Steps
variable {j : ℕ}

lemma dist_lt (ha : district n) (hb : district m) (H : Signal p)
    (hk : k ∈ zone) (he : score k n + 2*margin < score k m) :
    lengthAt F.f (F.date n) < lengthAt F.f (F.date m) := by
  have hl := (abs_le.mp (H.approximate F hk ha)).2
  have hu := (abs_le.mp (H.approximate F hk hb)).1
  by_contra! h
  linarith only [hl,hu,he,Real.sqrt_le_sqrt h]

lemma right_score : score launchHigh 19629 + 2*margin < score launchHigh 19628 := by
  norm_num [score,margin,launchHigh,estimate,reserve,cruise,center,offset]

lemma left_score : score launchLow 19650 + 2*margin < score launchLow 19651 := by
  norm_num [score,margin,launchLow,estimate,reserve,cruise,center,offset]

namespace Signal
variable (H : Signal p)
include H

theorem guard_left : cut (Curve.constant H.one) 19650 < launchLow := by
  let g := Curve.constant H.one
  obtain ⟨S⟩ := g.pull (zone_allowed zone_l)
  have h := dist_lt S (by constructor <;> decide : district 19650)
    (by constructor <;> decide : district 19651) H zone_l left_score
  exact ((report g S).compare 19650 19651 (by decide)).1.mp h

theorem guard_right : launchHigh < cut (Curve.constant H.one) 19628 := by
  let g := Curve.constant H.one
  obtain ⟨S⟩ := g.pull (zone_allowed zone_h)
  have h := dist_lt S (by constructor <;> decide : district 19629)
    (by constructor <;> decide : district 19628) H zone_h right_score
  exact ((report g S).compare 19628 19629 (by decide)).2.2.mp h

theorem winners (hk : k ∈ zone) (hs : Slot (Curve.constant H.one) k n) :
    n ∈ Icc 19629 19650 := by
  have ho := descending (Curve.constant H.one)
  have h₁ := ho.lt_iff_gt.mp (hs.1.trans_lt (hk.2.trans_lt H.guard_right))
  refine ⟨h₁,?_⟩
  by_contra! hm
  obtain ⟨j,hj⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  have h₂ := ho.antitone (show 19650 ≤ j by omega)
  exact H.guard_left.not_ge (hk.1.trans ((hs.2 j hj).trans h₂))

theorem switches (n : ℕ) :
    cut (Curve.constant H.one) n ∈ zone ↔ n ∈ Icc 19629 19649 := by
  let g := Curve.constant H.one
  have ho := descending g
  constructor
  · intro h
    exact ⟨ho.lt_iff_gt.mp (h.2.trans_lt H.guard_right),
      Nat.le_of_lt_succ (ho.lt_iff_gt.mp (H.guard_left.trans_le h.1))⟩
  rintro ⟨hl,hu⟩
  have hr := interlace g n
  exact ⟨((H.interior (n:=n+1) ⟨by omega,by omega⟩).1.trans hr.1).le,
    (hr.2.trans (H.interior ⟨hl,by omega⟩).2).le⟩
end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
