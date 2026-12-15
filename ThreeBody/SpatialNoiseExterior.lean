module

public import ThreeBody.SpatialNoiseInterior

/-! # Separating the two adjacent collision velocities outside the strip -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
variable (H : Signal p)
include H

lemma distant (hk : k ∈ zone) (hn : district n)
    (he : 4/10^15 < |k-Precise.estimate n|) :
    room < |k-(Curve.constant H.one).contact n| := by
  let g := Curve.constant H.one
  have ht := H.signed hk hn
  have hs : |(measure n p k - (k-g.contact n))| ≤ |k-g.contact n|/128 := by
    have hh := (g.response n (zone_allowed hk) (g.index n).1).1
    rw [(g.index n).2,sub_zero] at hh
    exact hh
  have ha := abs_sub_abs_le_abs_sub (k-Precise.estimate n) (measure n p k)
  rw [abs_sub_comm (k-Precise.estimate n)] at ha
  have hb := abs_sub_abs_le_abs_sub (measure n p k) (k-g.contact n)
  change 24/10^16 < |k-g.contact n|
  linarith only [hs,ht,he,ha,hb]

lemma below_strip :
    (Curve.constant H.one).contact 19651 + room < launchLow := by
  have ha := distant H zone_l (n:=19651) (by constructor <;> decide) (by
    norm_num [launchLow,Precise.estimate,Precise.center,Precise.reserve,Precise.cruise,Precise.offset])
  rw [abs_of_pos (sub_pos.mpr H.left_side.1)] at ha
  linarith

lemma above_strip :
    launchHigh + room < (Curve.constant H.one).contact 19628 := by
  have ha := distant H zone_h (n:=19628) (by constructor <;> decide) (by
    norm_num [launchHigh,Precise.estimate,Precise.center,Precise.reserve,Precise.cruise,Precise.offset])
  rw [abs_of_neg (sub_neg.mpr H.right_side.2)] at ha
  linarith

theorem exclusion (hk : k ∈ zone)
    (hn : |k-(Curve.constant H.one).contact n| ≤ room) : n ∈ Icc 19629 19650 := by
  have hh := (Curve.constant H.one).ordered
  have he := abs_le.mp hn
  constructor
  · by_contra! hm
    have ht := hh.antitone (show n ≤ 19628 by omega)
    linarith only [he.1,hk.2,ht,above_strip H]
  by_contra! hm
  have ht := hh.antitone (show 19651 ≤ n by omega)
  linarith only [he.2,hk.1,ht,below_strip H]

end Tidal.Shooting.Noise

end ThreeBody.Space
