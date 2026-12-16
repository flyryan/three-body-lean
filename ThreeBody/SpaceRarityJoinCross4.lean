module

public import ThreeBody.SpaceRarityJoinCross3

/-! # Upper bounds on common factors for block 5 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma cross4_5 : dataSet.Overlap (slice4) (slice5) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross4_6 : dataSet.Overlap (slice4) (slice6) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross4_7 : dataSet.Overlap (slice4) (slice7) 10000 := by
  unfold Overlap
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
