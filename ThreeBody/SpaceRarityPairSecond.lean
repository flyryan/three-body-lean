module

public import ThreeBody.SpaceRarityJoin401
public import ThreeBody.SpaceRarityJoinU
public import ThreeBody.SpaceRarityJoinV

/-! # A sign change certified at a real conjugate -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Place.Strip

/-- At this other real root the transformed split has the opposite sign. -/
def farther : ℤ :=
  1060055061437701619563009701669332055026037480341163792029035643238725930257390642568151056969917692983649933025066052786093045104684532997417318257340

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

lemma second_sign : changes farther (farther+1) denom P := by
  unfold changes
  decide +kernel

lemma second_bounds : (bracket farther (farther+1) denom U).2 < 0 ∧
    0 < (bracket farther (farther+1) denom V).1 := by
  decide +kernel

theorem second_root : ∃ s : ℝ, Place.Strip.evaluate s P=0 ∧
    Place.Strip.evaluate s U < 0 ∧ 0 < Place.Strip.evaluate s V := by
  obtain ⟨s, hs, hp⟩ := root_between second_sign
  exact ⟨s, hp, (bracket_le hs U).2.trans_lt (by exact_mod_cast second_bounds.1),
    (Int.cast_pos.mpr second_bounds.2).trans_le (bracket_le hs V).1⟩

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
