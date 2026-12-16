module

public import ThreeBody.SpaceRarityJoinTable4

/-! # Four polynomial congruences at each power of two with exponent 5032 through 5039 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5032 : dataSet.passes TestZero.required 5032 = true := by decide +kernel
lemma result5033 : dataSet.passes TestZero.required 5033 = true := by decide +kernel
lemma result5034 : dataSet.passes TestZero.required 5034 = true := by decide +kernel
lemma result5035 : dataSet.passes TestZero.required 5035 = true := by decide +kernel

def places8 : List ℕ := [5032,5033,5034,5035]
theorem check8 : places8.all (dataSet.passes TestZero.required) = true := by
  simp only [places8, List.all_cons, List.all_nil, Bool.and_true,
    result5032, result5033, result5034, result5035]

lemma result5036 : dataSet.passes TestZero.required 5036 = true := by decide +kernel
lemma result5037 : dataSet.passes TestZero.required 5037 = true := by decide +kernel
lemma result5038 : dataSet.passes TestZero.required 5038 = true := by decide +kernel
lemma result5039 : dataSet.passes TestZero.required 5039 = true := by decide +kernel

def places9 : List ℕ := [5036,5037,5038,5039]
theorem check9 : places9.all (dataSet.passes TestZero.required) = true := by
  simp only [places9, List.all_cons, List.all_nil, Bool.and_true,
    result5036, result5037, result5038, result5039]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
