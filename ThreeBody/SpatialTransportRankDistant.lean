module

public import ThreeBody.SpatialTransportRanking
public import ThreeBody.SpatialTransportDistant

/-! # All visits, entries, exits and the unique closest pair at input radius 2^(-62) -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended
variable {b : Box} {gs : List Transport.Bundle}

set_option maxHeartbeats 9500000 in
theorem distantOrder : Breakdown distantStudy ⟨8,by decide⟩ 15 12 := by
  constructor
  · decide +kernel
  · unfold Expected
    decide +kernel
  · decide +kernel
  · rfl

theorem rankDistant (hc : distantStudy.test gs = some b)
    (h : Cube (1/2^62) M Q V) :
    ∃! F, Ranked distantStudy ⟨8,by decide⟩ 15 12 b M Q V F := by
  refine Study.ranked hc (by decide +kernel) distantOrder ?_
  change Cube (((1:ℚ)/2^62:ℚ):ℝ) M Q V
  push_cast
  exact h

theorem countsDistant (h : Ranked distantStudy ⟨8,by decide⟩ 15 12 b M Q V F) :
    (Extended.Turns F 0 49).ncard = 27 ∧ (CloseVisits F 49).ncard = 27 ∧
    (Surface.contacts F 0 49).ncard = 54 ∧ (Surface.events F 0 49).ncard = 81 := by
  have ht : ((distantStudy.job.stop:ℚ):ℝ) = 49 := by
    change ((49:ℚ):ℝ) = _
    norm_num
  rw [← ht]
  exact ⟨h.count,h.visits,h.contacts,h.events⟩

end Newton.Family

end ThreeBody.Space
