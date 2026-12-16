module

public import ThreeBody.SpaceRarityJoinTable1

/-! # Four polynomial congruences at each power of two with exponent 5008 through 5015 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5008 : dataSet.passes TestZero.required 5008 = true := by decide +kernel
lemma result5009 : dataSet.passes TestZero.required 5009 = true := by decide +kernel
lemma result5010 : dataSet.passes TestZero.required 5010 = true := by decide +kernel
lemma result5011 : dataSet.passes TestZero.required 5011 = true := by decide +kernel

def places2 : List ℕ := [5008,5009,5010,5011]
theorem check2 : places2.all (dataSet.passes TestZero.required) = true := by
  simp only [places2, List.all_cons, List.all_nil, Bool.and_true,
    result5008, result5009, result5010, result5011]

lemma result5012 : dataSet.passes TestZero.required 5012 = true := by decide +kernel
lemma result5013 : dataSet.passes TestZero.required 5013 = true := by decide +kernel
lemma result5014 : dataSet.passes TestZero.required 5014 = true := by decide +kernel
lemma result5015 : dataSet.passes TestZero.required 5015 = true := by decide +kernel

def places3 : List ℕ := [5012,5013,5014,5015]
theorem check3 : places3.all (dataSet.passes TestZero.required) = true := by
  simp only [places3, List.all_cons, List.all_nil, Bool.and_true,
    result5012, result5013, result5014, result5015]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
