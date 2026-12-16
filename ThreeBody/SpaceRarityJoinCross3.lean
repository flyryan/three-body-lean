module

public import ThreeBody.SpaceRarityJoinCross2

/-! # Upper bounds on common factors for block 4 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma cross3_4 : dataSet.Overlap (slice3) (slice4) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross3_5 : dataSet.Overlap (slice3) (slice5) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross3_6 : dataSet.Overlap (slice3) (slice6) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross3_7 : dataSet.Overlap (slice3) (slice7) 10000 := by
  unfold Overlap
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
