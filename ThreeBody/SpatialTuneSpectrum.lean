module

public import ThreeBody.SpatialTuneGlobal
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Distance to the closure of the collision-producing launches -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Curve
variable {φ : ℝ → ℝ} (H : Curve φ) {n m : ℕ}
include H

def spectrum : Set ℝ := insert H.tuned (range H.contact)

/-- Distance in the initial velocity parameter to the nearest collision
launch, including their one limit point. -/
def margin (k : ℝ) : ℝ := Metric.infDist k H.spectrum

lemma compact : IsCompact H.spectrum := H.accumulates.isCompact_insert_range

lemma inhabited : H.spectrum.Nonempty := ⟨_,mem_insert _ _⟩

lemma nonnegative (k : ℝ) : 0 ≤ H.margin k := Metric.infDist_nonneg

lemma nearest (k : ℝ) : ∃ a ∈ H.spectrum, H.margin k = |k-a| := by
  obtain ⟨a,ha,hh⟩ := H.compact.exists_infDist_eq_dist H.inhabited k
  exact ⟨a,ha,hh.trans (Real.dist_eq _ _)⟩

lemma zero (k : ℝ) : H.margin k = 0 ↔ k = H.tuned ∨ ∃ n, k = H.contact n := by
  unfold margin
  rw [←H.compact.isClosed.mem_iff_infDist_zero H.inhabited]
  simp only [spectrum,mem_insert_iff,mem_range,eq_comm]

lemma margin_pass (k : ℝ) (n : ℕ) : H.margin k ≤ |k-H.contact n| := by
  rw [← Real.dist_eq]
  exact Metric.infDist_le_dist_of_mem (mem_insert_of_mem _ (mem_range_self n))

lemma margin_limit (k : ℝ) : H.margin k ≤ |k-H.tuned| := by
  rw [← Real.dist_eq]
  exact Metric.infDist_le_dist_of_mem (mem_insert _ _)

lemma margin_bound (hk : |k| ≤ 1/100) : H.margin k ≤ 1 :=
  (H.margin_limit k).trans ((abs_sub _ _).trans (by linarith only [hk,H.result.1]))

end Curve

end Tidal.Shooting.Slow

end ThreeBody.Space
