module

public import ThreeBody.SpatialPerPair
public import ThreeBody.SpatialLongHistory

/-! # The pair that never enters and exact counts for both others -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {F : ℝ → Triple3} {plan : Survey} {b : Box} {eQ eV : ℚ} {gs : List Panel}

/-- A and B never come within the cutoff of one another, including
both endpoints. The other two pairs have the indicated numbers of turns. -/
structure Totals (F : ℝ → Triple3) (e : ℝ) (ac bc : ℕ) : Prop where
  apart : ∀ t ∈ Icc (0:ℝ) e, 3/5 ≤ distance F .ab t
  acCount : (ForPair F 0 e .ac).ncard = ac
  bcCount : (ForPair F 0 e .bc).ncard = bc

def Expected (ms : List Report) (ac bc : ℕ) :=
  (indices ms .ab).card = 0 ∧ (indices ms .ac).card = ac ∧ (indices ms .bc).card = bc

set_option maxHeartbeats 3000000 in
theorem split24 : Expected time24.marks 6 7 := by unfold Expected; decide +kernel

set_option maxHeartbeats 3000000 in
theorem split49 : Expected time49.marks 15 12 := by unfold Expected; decide +kernel

theorem Passed.totals (hc : Passed plan eQ eV gs b) (hr : Result plan eQ eV F b)
    {ac bc : ℕ} (h : Expected plan.marks ac bc) : Totals F plan.finish ac bc := by
  have hf : (problem 1).Flight (Enclosures.TestFlight.valid 1) univ F :=
    (Enclosures.TestFlight.flight_iff _ _ _).mpr (by simpa using hr.flight)
  obtain ⟨τ,he,_⟩ := hr.history
  have W := windows hf hc.path he.toEnumeration hc.clear
  have hl := W.safe 0
  have hd := W.safe (Fin.last plan.marks.length)
  rw [W.first] at hl
  rw [W.last] at hd
  exact ⟨excluded he hl hd h.1,(pair_count he.toEnumeration .ac).trans h.2.1,
    (pair_count he.toEnumeration .bc).trans h.2.2⟩

end Newton.Extended

end ThreeBody.Space
