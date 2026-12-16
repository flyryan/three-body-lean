module

public import ThreeBody.SpaceRarityJoinInputs

/-! # Four polynomial congruences at each power of two with exponent 5000 through 5007 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5000 : dataSet.passes TestZero.required 5000 = true := by decide +kernel
lemma result5001 : dataSet.passes TestZero.required 5001 = true := by decide +kernel
lemma result5002 : dataSet.passes TestZero.required 5002 = true := by decide +kernel
lemma result5003 : dataSet.passes TestZero.required 5003 = true := by decide +kernel

def places0 : List ℕ := [5000,5001,5002,5003]
theorem check0 : places0.all (dataSet.passes TestZero.required) = true := by
  simp only [places0, List.all_cons, List.all_nil, Bool.and_true,
    result5000, result5001, result5002, result5003]

lemma result5004 : dataSet.passes TestZero.required 5004 = true := by decide +kernel
lemma result5005 : dataSet.passes TestZero.required 5005 = true := by decide +kernel
lemma result5006 : dataSet.passes TestZero.required 5006 = true := by decide +kernel
lemma result5007 : dataSet.passes TestZero.required 5007 = true := by decide +kernel

def places1 : List ℕ := [5004,5005,5006,5007]
theorem check1 : places1.all (dataSet.passes TestZero.required) = true := by
  simp only [places1, List.all_cons, List.all_nil, Bool.and_true,
    result5004, result5005, result5006, result5007]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
