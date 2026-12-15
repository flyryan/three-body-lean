module

public import ThreeBody.SpaceFlyoutPreciseBox

/-! # Which side of the strip contains the last contact -/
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
namespace Signal
variable (H : Signal p)
include H

lemma below (hk : k ∈ zone) (h : district n) (he : k-estimate n < -(9/10^16)) :
    k < (Curve.constant H.one).contact n := by
  let g := Curve.constant H.one
  have hi := (abs_le.mp (H.signed hk h)).2
  apply (g.finite n).reflect (g.index n).1 (zone_allowed hk)
  rw [(g.index n).2]
  linarith only [he,hi]

lemma above (hk : k ∈ zone) (h : district n) (he : 9/10^16 < k-estimate n) :
    (Curve.constant H.one).contact n < k := by
  let g := Curve.constant H.one
  have hi := (abs_le.mp (H.signed hk h)).1
  apply (g.finite n).reflect (zone_allowed hk) (g.index n).1
  rw [(g.index n).2]
  linarith only [he,hi]

theorem left_side :
    (Curve.constant H.one).contact 19651 < launchLow ∧
      launchLow < (Curve.constant H.one).contact 19650 := by
  refine ⟨H.above zone_l (by constructor <;> decide) ?_,
    H.below zone_l (by constructor <;> decide) ?_⟩ <;>
    norm_num [estimate,center,reserve,cruise,offset,launchLow]

theorem right_side :
    (Curve.constant H.one).contact 19629 < launchHigh ∧
      launchHigh < (Curve.constant H.one).contact 19628 := by
  refine ⟨H.above zone_h (by constructor <;> decide) ?_,
    H.below zone_h (by constructor <;> decide) ?_⟩ <;>
    norm_num [estimate,center,reserve,cruise,offset,launchHigh]

theorem interior (hn : n ∈ Icc 19629 19650) :
    (Curve.constant H.one).contact n ∈ Ioo launchLow launchHigh := by
  have ho := (Curve.constant H.one).ordered.antitone
  exact ⟨H.left_side.2.trans_le (ho hn.2),(ho hn.1).trans_lt H.right_side.1⟩

theorem indices (n : ℕ) :
    (Curve.constant H.one).contact n ∈ zone ↔ n ∈ Icc 19629 19650 := by
  have ho := (Curve.constant H.one).ordered
  refine ⟨fun hh => ?_, fun hn => Ioo_subset_Icc_self (H.interior hn)⟩
  have hi := ho.lt_iff_gt.mp (hh.2.trans_lt H.right_side.2)
  have hl := ho.lt_iff_gt.mp (H.left_side.1.trans_le hh.1)
  exact ⟨hi, Nat.le_of_lt_succ hl⟩

theorem prediction (hn : n ∈ Icc 19629 19650) :
    |(Curve.constant H.one).contact n - estimate n| ≤ 9/10^16 := by
  have h : district n := by
    obtain ⟨hl,hu⟩ := hn
    constructor <;> omega
  have he := H.signed ((H.indices n).mpr hn) h
  rw [((Curve.constant H.one).index n).2,zero_sub,abs_neg] at he
  exact he
end Signal

end Tidal.Shooting.Precise

end ThreeBody.Space
