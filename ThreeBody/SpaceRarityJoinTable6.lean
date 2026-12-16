module

public import ThreeBody.SpaceRarityJoinTable5

/-! # Four polynomial congruences at each power of two with exponent 5040 through 5047 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5040 : dataSet.passes TestZero.required 5040 = true := by decide +kernel
lemma result5041 : dataSet.passes TestZero.required 5041 = true := by decide +kernel
lemma result5042 : dataSet.passes TestZero.required 5042 = true := by decide +kernel
lemma result5043 : dataSet.passes TestZero.required 5043 = true := by decide +kernel

def places10 : List ℕ := [5040,5041,5042,5043]
theorem check10 : places10.all (dataSet.passes TestZero.required) = true := by
  simp only [places10, List.all_cons, List.all_nil, Bool.and_true,
    result5040, result5041, result5042, result5043]

lemma result5044 : dataSet.passes TestZero.required 5044 = true := by decide +kernel
lemma result5045 : dataSet.passes TestZero.required 5045 = true := by decide +kernel
lemma result5046 : dataSet.passes TestZero.required 5046 = true := by decide +kernel
lemma result5047 : dataSet.passes TestZero.required 5047 = true := by decide +kernel

def places11 : List ℕ := [5044,5045,5046,5047]
theorem check11 : places11.all (dataSet.passes TestZero.required) = true := by
  simp only [places11, List.all_cons, List.all_nil, Bool.and_true,
    result5044, result5045, result5046, result5047]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
