module

public import ThreeBody.SpaceRarityJoinCross1

/-! # Upper bounds on common factors for block 3 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma cross2_3 : dataSet.Overlap (slice2) (slice3) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross2_4 : dataSet.Overlap (slice2) (slice4) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross2_5 : dataSet.Overlap (slice2) (slice5) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross2_6 : dataSet.Overlap (slice2) (slice6) 10000 := by
  unfold Overlap
  decide +kernel

lemma cross2_7 : dataSet.Overlap (slice2) (slice7) 10000 := by
  unfold Overlap
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
