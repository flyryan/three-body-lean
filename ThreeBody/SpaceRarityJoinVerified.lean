module

public import ThreeBody.SpaceRarityJoinCross6
public import ThreeBody.SpaceRarityJoin401

/-! # Assembling the four integral polynomial identities -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

lemma pool2_0 : 2^32134000 ≤ dataSet.joint (slice0++slice1) := by
  exact append_bits
    cross0_1
    bits0 bits1 (by decide)

lemma pool2_2 : 2^32134000 ≤ dataSet.joint (slice2++slice3) := by
  exact append_bits
    cross2_3
    bits2 bits3 (by decide)

lemma pool2_4 : 2^32134000 ≤ dataSet.joint (slice4++slice5) := by
  exact append_bits
    cross4_5
    bits4 bits5 (by decide)

lemma pool2_6 : 2^32134000 ≤ dataSet.joint (slice6++slice7) := by
  exact append_bits
    cross6_7
    bits6 bits7 (by decide)

lemma pool4_0 : 2^64228000 ≤ dataSet.joint ((slice0++slice1)++(slice2++slice3)) := by
  exact append_bits
    ((cross0_2.add cross0_3).combine
      (cross1_2.add cross1_3))
    pool2_0 pool2_2 (by decide)

lemma pool4_4 : 2^64228000 ≤ dataSet.joint ((slice4++slice5)++(slice6++slice7)) := by
  exact append_bits
    ((cross4_6.add cross4_7).combine
      (cross5_6.add cross5_7))
    pool2_4 pool2_6 (by decide)

lemma pool8_0 : 2^128296000 ≤ dataSet.joint (((slice0++slice1)++(slice2++slice3))++((slice4++slice5)++(slice6++slice7))) := by
  exact append_bits
    ((((cross0_4.add cross0_5).add (cross0_6.add cross0_7)).combine
      ((cross1_4.add cross1_5).add (cross1_6.add cross1_7))).combine
      (((cross2_4.add cross2_5).add (cross2_6.add cross2_7)).combine
      ((cross3_4.add cross3_5).add (cross3_6.add cross3_7))))
    pool4_0 pool4_4 (by decide)

def places : List ℕ := (((slice0++slice1)++(slice2++slice3))++((slice4++slice5)++(slice6++slice7)))

lemma packed : 128233000 < (dataSet.joint places).log2 :=
  log_ok pool8_0 (by decide)

theorem all_tests : ∀ i ∈ places, dataSet.passes required i=true := by
  apply List.all_eq_true.mp
  simp only [places, List.all_append, Bool.and_true,
    slice0, slice1, slice2, slice3, slice4, slice5, slice6, slice7,
    check0, check1, check2, check3, check4, check5, check6, check7,
    check8, check9, check10, check11, check12, check13, check14, check15]

theorem verified : dataSet.Evidence required := by
  refine ⟨irreducible, ?_, limits, places, 128233000, measured, enough, packed, all_tests⟩
  change 0 < (Place.Strip.poly P).natDegree
  rw [degree]
  decide

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
