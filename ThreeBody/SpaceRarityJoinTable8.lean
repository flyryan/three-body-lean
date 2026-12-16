module

public import ThreeBody.SpaceRarityJoinTable7

/-! # Four polynomial congruences at each power of two with exponent 5056 through 5063 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5056 : dataSet.passes TestZero.required 5056 = true := by decide +kernel
lemma result5057 : dataSet.passes TestZero.required 5057 = true := by decide +kernel
lemma result5058 : dataSet.passes TestZero.required 5058 = true := by decide +kernel
lemma result5059 : dataSet.passes TestZero.required 5059 = true := by decide +kernel

def places14 : List ℕ := [5056,5057,5058,5059]
theorem check14 : places14.all (dataSet.passes TestZero.required) = true := by
  simp only [places14, List.all_cons, List.all_nil, Bool.and_true,
    result5056, result5057, result5058, result5059]

lemma result5060 : dataSet.passes TestZero.required 5060 = true := by decide +kernel
lemma result5061 : dataSet.passes TestZero.required 5061 = true := by decide +kernel
lemma result5062 : dataSet.passes TestZero.required 5062 = true := by decide +kernel
lemma result5063 : dataSet.passes TestZero.required 5063 = true := by decide +kernel

def places15 : List ℕ := [5060,5061,5062,5063]
theorem check15 : places15.all (dataSet.passes TestZero.required) = true := by
  simp only [places15, List.all_cons, List.all_nil, Bool.and_true,
    result5060, result5061, result5062, result5063]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
