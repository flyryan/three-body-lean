module

public import ThreeBody.SpatialTransportRanking
public import ThreeBody.SpatialTransportSharp

/-! # All visits, entries, exits and the unique closest pair at input radius 2^(-144) -/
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
theorem sharpOrder : Breakdown sharpStudy ⟨4,by decide⟩ 3 4 := by
  constructor
  · decide +kernel
  · unfold Expected
    decide +kernel
  · decide +kernel
  · rfl

theorem rankSharp (hc : sharpStudy.test gs = some b)
    (h : Cube (1/2^144) M Q V) :
    ∃! F, Ranked sharpStudy ⟨4,by decide⟩ 3 4 b M Q V F := by
  refine Study.ranked hc (by decide +kernel) sharpOrder ?_
  change Cube (((1:ℚ)/2^144:ℚ):ℝ) M Q V
  push_cast
  exact h

theorem countsSharp (h : Ranked sharpStudy ⟨4,by decide⟩ 3 4 b M Q V F) :
    (Extended.Turns F 0 12).ncard = 7 ∧ (CloseVisits F 12).ncard = 7 ∧
    (Surface.contacts F 0 12).ncard = 14 ∧ (Surface.events F 0 12).ncard = 21 := by
  have ht : ((sharpStudy.job.stop:ℚ):ℝ) = 12 := by
    change ((12:ℚ):ℝ) = _
    norm_num
  rw [← ht]
  exact ⟨h.count,h.visits,h.contacts,h.events⟩

end Newton.Family

end ThreeBody.Space
