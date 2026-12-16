module

public import ThreeBody.SpaceRarityJoinCross4

/-! # Upper bounds on common factors for block 6 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma cross5_6 : dataSet.Overlap (slice5) (slice6) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross5_7 : dataSet.Overlap (slice5) (slice7) 10000 := by
  unfold Overlap
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
