module

public import ThreeBody.SpatialNoiseContactBound

/-! # A continuous nondecreasing adjustment localized to a single collision setting -/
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
variable {x y z : ℝ} {hp : 1 ≤ p}
/-- Flatten the central interval of radius d to c. Two ramps of slope
two restore the identity outside the interval of radius 2d. -/
def flatten (c d x : ℝ) :=
  min c (max x (2*x-c+2*d)) + max c (min x (2*x-c-2*d)) - c

lemma flat_continuous (c d : ℝ) : Continuous (flatten c d) := by
  unfold flatten
  fun_prop

lemma flat_monotone (c d : ℝ) : Monotone (flatten c d) := by
  intro x y h
  unfold flatten
  gcongr

lemma flat_middle (h : |x-z| ≤ d) : flatten z d x = z := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [flatten,min_eq_left (le_max_of_le_right (by linarith only [hl])),
    max_eq_left (min_le_of_right_le (by linarith only [hu]))]
  ring

lemma flat_far (h : 2*d ≤ |x-z|) : flatten z d x = x := by
  rcases le_total x z with hh|hh
  · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at h
    rw [flatten,max_eq_left (by linarith only [h]),min_eq_right hh,
      max_eq_left (min_le_of_left_le hh)]
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hh)] at h
  rw [flatten,min_eq_left (le_max_of_le_left hh),min_eq_left (by linarith only [h]),
    max_eq_right hh]
  ring

lemma flat_error (hd : 0 ≤ d) (x z : ℝ) : |flatten z d x-x| ≤ d := by
  unfold flatten
  rw [abs_le]
  constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith

end Tidal.Shooting.Noise

end ThreeBody.Space
