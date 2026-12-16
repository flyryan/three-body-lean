module

public import ThreeBody.SpaceRarityJoinTable2

/-! # Four polynomial congruences at each power of two with exponent 5016 through 5023 -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

lemma result5016 : dataSet.passes TestZero.required 5016 = true := by decide +kernel
lemma result5017 : dataSet.passes TestZero.required 5017 = true := by decide +kernel
lemma result5018 : dataSet.passes TestZero.required 5018 = true := by decide +kernel
lemma result5019 : dataSet.passes TestZero.required 5019 = true := by decide +kernel

def places4 : List ℕ := [5016,5017,5018,5019]
theorem check4 : places4.all (dataSet.passes TestZero.required) = true := by
  simp only [places4, List.all_cons, List.all_nil, Bool.and_true,
    result5016, result5017, result5018, result5019]

lemma result5020 : dataSet.passes TestZero.required 5020 = true := by decide +kernel
lemma result5021 : dataSet.passes TestZero.required 5021 = true := by decide +kernel
lemma result5022 : dataSet.passes TestZero.required 5022 = true := by decide +kernel
lemma result5023 : dataSet.passes TestZero.required 5023 = true := by decide +kernel

def places5 : List ℕ := [5020,5021,5022,5023]
theorem check5 : places5.all (dataSet.passes TestZero.required) = true := by
  simp only [places5, List.all_cons, List.all_nil, Bool.and_true,
    result5020, result5021, result5022, result5023]

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
