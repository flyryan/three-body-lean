module

public import ThreeBody.SpaceRarityJoinTable6

/-! # Four polynomial congruences at each power of two with exponent 5048 through 5055 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5048 : dataSet.passes TestZero.required 5048 = true := by decide +kernel
lemma result5049 : dataSet.passes TestZero.required 5049 = true := by decide +kernel
lemma result5050 : dataSet.passes TestZero.required 5050 = true := by decide +kernel
lemma result5051 : dataSet.passes TestZero.required 5051 = true := by decide +kernel

def places12 : List ℕ := [5048,5049,5050,5051]
theorem check12 : places12.all (dataSet.passes TestZero.required) = true := by
  simp only [places12, List.all_cons, List.all_nil, Bool.and_true,
    result5048, result5049, result5050, result5051]

lemma result5052 : dataSet.passes TestZero.required 5052 = true := by decide +kernel
lemma result5053 : dataSet.passes TestZero.required 5053 = true := by decide +kernel
lemma result5054 : dataSet.passes TestZero.required 5054 = true := by decide +kernel
lemma result5055 : dataSet.passes TestZero.required 5055 = true := by decide +kernel

def places13 : List ℕ := [5052,5053,5054,5055]
theorem check13 : places13.all (dataSet.passes TestZero.required) = true := by
  simp only [places13, List.all_cons, List.all_nil, Bool.and_true,
    result5052, result5053, result5054, result5055]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
