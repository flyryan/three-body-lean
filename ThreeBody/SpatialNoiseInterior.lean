module

public import ThreeBody.SpaceFlyoutPreciseExact
public import ThreeBody.WaveFiveResults

/-! # All twenty-two contact velocities have room on both sides -/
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
/-- A closed velocity radius. Its value is larger than the radii used
in the finite probability estimates below. -/
def room : ℝ := 24/10^16

variable (H : Signal p)
include H

lemma all_levels : Levels (Curve.constant H.one) launchLow launchHigh 19629 19650 :=
  H.levels (fun _ hk => band H.one H.top hk.1 hk.2)

lemma lower_contact : launchLow + room < (Curve.constant H.one).contact 19650 := by
  have he : launchLow + room < estimate 19650 - 9/10^16 := by
    norm_num [Precise.estimate,Precise.center,Precise.reserve,Precise.cruise,Precise.offset,launchLow,room]
  have hi := (abs_le.mp (H.prediction (n:=19650) (by constructor <;> decide))).1
  linarith only [he,hi]

lemma upper_contact : (Curve.constant H.one).contact 19629 + room < launchHigh := by
  have he : estimate 19629 + 9/10^16 + room < launchHigh := by
    norm_num [Precise.estimate,Precise.center,Precise.reserve,Precise.cruise,Precise.offset,launchHigh,room]
  have hi := (abs_le.mp (H.prediction (n:=19629) (by constructor <;> decide))).2
  linarith only [he,hi]

theorem inward (hn : n ∈ Icc 19629 19650) :
    launchLow + room < (Curve.constant H.one).contact n ∧
    (Curve.constant H.one).contact n + room < launchHigh :=
  ⟨(lower_contact H).trans_le ((Curve.constant H.one).ordered.antitone hn.2),
    lt_of_le_of_lt (add_le_add_left ((Curve.constant H.one).ordered.antitone hn.1) _)
      (upper_contact H)⟩

end Tidal.Shooting.Noise

end ThreeBody.Space
