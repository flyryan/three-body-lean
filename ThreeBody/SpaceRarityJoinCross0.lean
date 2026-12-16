module

public import ThreeBody.SpaceRarityJoinSlices

/-! # Upper bounds on common factors for block 1 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma cross0_1 : dataSet.Overlap (slice0) (slice1) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross0_2 : dataSet.Overlap (slice0) (slice2) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross0_3 : dataSet.Overlap (slice0) (slice3) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross0_4 : dataSet.Overlap (slice0) (slice4) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross0_5 : dataSet.Overlap (slice0) (slice5) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross0_6 : dataSet.Overlap (slice0) (slice6) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross0_7 : dataSet.Overlap (slice0) (slice7) 10000 := by
  unfold Overlap
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
