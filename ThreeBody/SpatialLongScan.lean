module

public import ThreeBody.SpatialLongAccept
public import ThreeBody.SpaceNewtonScanProof

/-! # The single pass implies the full checks on the same input -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Extended
open Enclosures.TestFlight (problem)

variable {gs : List Panel} {b : Box} {plan : Survey}

/-- The complete trajectory and event tests, with explicit precision. -/
structure Passed (plan : Survey) (eQ eV : ℚ) (gs : List Panel) (b : Box) : Prop where
  pos : 0 < plan.finish
  path : verify (problem 1) plan.finish (1/2500) eQ eV gs = some b
  census : count (origin (problem 1)) gs plan.marks = true
  clear : splits plan.marks plan.cuts plan.finish gs = true

theorem full (h : accept plan gs = some b) : Passed plan (1/10^24) (1/10^23) gs b := by
  obtain ⟨ht,hn,hc,hv⟩ := passes h
  exact ⟨ht,hv,hn,hc⟩

/-- Both endpoint errors must be below 10⁻⁵⁰ for the longer run. -/
def precise (plan : Survey) (gs : List Panel) : Option Box :=
  if 0 < plan.finish ∧ count (origin (problem 1)) gs plan.marks = true ∧
      splits plan.marks plan.cuts plan.finish gs = true then
    verify (problem 1) plan.finish (1/2500) (1/10^50) (1/10^50) gs
  else none

theorem fine (h : precise plan gs = some b) : Passed plan (1/10^50) (1/10^50) gs b := by
  unfold precise at h
  split at h
  · next hp => exact ⟨hp.1,h,hp.2.1,hp.2.2⟩
  contradiction

def streamed (plan : Survey) (gs : List Panel) : Option Box :=
  Scan.accept (problem 1) plan.finish (1/2500) (1/10^50) (1/10^50) plan.marks plan.cuts gs

theorem streamed_ok (h : streamed plan gs = some b) : precise plan gs = some b := by
  obtain ⟨ht,hv,hn,hc⟩ := Scan.accept_ok h
  unfold precise
  rw [ite_eq_left (show 0 < plan.finish ∧ _ ∧ _ from ⟨ht,hn,hc⟩)]
  exact hv

end Newton.Extended

end ThreeBody.Space
