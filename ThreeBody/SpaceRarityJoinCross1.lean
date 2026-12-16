module

public import ThreeBody.SpaceRarityJoinCross0

/-! # Upper bounds on common factors for block 2 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma cross1_2 : dataSet.Overlap (slice1) (slice2) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross1_3 : dataSet.Overlap (slice1) (slice3) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross1_4 : dataSet.Overlap (slice1) (slice4) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross1_5 : dataSet.Overlap (slice1) (slice5) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross1_6 : dataSet.Overlap (slice1) (slice6) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross1_7 : dataSet.Overlap (slice1) (slice7) 10000 := by
  unfold Overlap
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
