module

public import ThreeBody.SpaceNewtonEventResult

/-! # Checking a proposed sequence of encounters over a longer interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

/-- Each report has one label and two open intervals. A time cut
between consecutive reports must have all pairs at least 3/5 apart. -/
structure Survey where
  finish : ℚ
  marks : List Report
  cuts : Fin (marks.length+1) → ℚ

def accept (plan : Survey) (gs : List Panel) : Option Box :=
  if 0 < plan.finish ∧ count (origin (problem 1)) gs plan.marks = true ∧
      splits plan.marks plan.cuts plan.finish gs = true then
    verify (problem 1) plan.finish (1/2500) (1/10^24) (1/10^23) gs
  else none

lemma passes {plan : Survey} {gs : List Panel} {b : Box} (h : accept plan gs = some b) :
    0 < plan.finish ∧ count (origin (problem 1)) gs plan.marks = true ∧
    splits plan.marks plan.cuts plan.finish gs = true ∧
    verify (problem 1) plan.finish (1/2500) (1/10^24) (1/10^23) gs = some b := by
  unfold accept at h
  split at h
  · next hp => exact ⟨hp.1,hp.2.1,hp.2.2,h⟩
  contradiction

end Newton.Extended

end ThreeBody.Space
