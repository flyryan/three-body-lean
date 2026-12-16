module

public import ThreeBody.SpaceRarityJoinTable3

/-! # Four polynomial congruences at each power of two with exponent 5024 through 5031 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5024 : dataSet.passes TestZero.required 5024 = true := by decide +kernel
lemma result5025 : dataSet.passes TestZero.required 5025 = true := by decide +kernel
lemma result5026 : dataSet.passes TestZero.required 5026 = true := by decide +kernel
lemma result5027 : dataSet.passes TestZero.required 5027 = true := by decide +kernel

def places6 : List ℕ := [5024,5025,5026,5027]
theorem check6 : places6.all (dataSet.passes TestZero.required) = true := by
  simp only [places6, List.all_cons, List.all_nil, Bool.and_true,
    result5024, result5025, result5026, result5027]

lemma result5028 : dataSet.passes TestZero.required 5028 = true := by decide +kernel
lemma result5029 : dataSet.passes TestZero.required 5029 = true := by decide +kernel
lemma result5030 : dataSet.passes TestZero.required 5030 = true := by decide +kernel
lemma result5031 : dataSet.passes TestZero.required 5031 = true := by decide +kernel

def places7 : List ℕ := [5028,5029,5030,5031]
theorem check7 : places7.all (dataSet.passes TestZero.required) = true := by
  simp only [places7, List.all_cons, List.all_nil, Bool.and_true,
    result5028, result5029, result5030, result5031]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
