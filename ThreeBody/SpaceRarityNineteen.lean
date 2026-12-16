module

public import ThreeBody.SpaceRarityEdges
public import ThreeBody.SpaceRarityBezout

/-! # Exclusion of the moving branch modulo 19 -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place
open Strip

namespace Nineteen

-- begin tables
def first : Strip.Rows :=
  [[0, 0, -165765625, -16093750, -390625],
   [0, 0, 7792593750, 851437500, 22968750],
   [0, 0, -107804390625, -11908968750, -337640625],
   [0, 0, 381307500000, 23152500000],
   [622402704000000, -622402704000000, -396900000000],
   [-41765197320000000, -3581285400000000],
   [444300892200000000, 50763299400000000],
   [1240842537000000000, -26381025000000000],
   [-16724589750000000000, -1400726250000000000],
   [66017085750000000000, 5883050250000000000],
   [50426145000000000000]]

def second : Strip.Rows :=
  [[3912806898000, -4936842237600, -253690542000],
   [-503980378846560, 1641134144160, 2172169742400],
   [12191845983164100, 1860521803493400, 65168592646500],
   [-78969944696544000, -16090960314717000, -665904089655000],
   [-501508077541515000, -38395860613110000, -721362210975000],
   [6785462979706950000, 905937630822000000, 31711342556250000],
   [-29684839790182500000, -4111242768360000000, -129578314477500000],
   [14237741817337500000, 1913656574812500000],
   [33963383916000000000]]

def witnesses : List Strip.Witness :=
  [([9, 10, 6, 14, 10, 8, 17, 17], [9, 16, 11, 1, 0, 1, 17, 11, 4, 8]),
   ([13, 17, 2, 5, 3, 10, 4, 9], [1, 1, 15, 18, 17, 3, 2, 4, 16, 2]),
   ([7, 7, 7, 8, 4, 16, 6, 12], [13, 8, 11, 0, 10, 2, 15, 12, 12, 9]),
   ([15, 2, 8, 14, 10, 16, 8, 2], [15, 17, 14, 17, 10, 14, 10, 12, 13, 11]),
   ([2, 10, 7, 14, 0, 15, 10, 3], [0, 10, 1, 2, 14, 16, 11, 15, 10, 7]),
   ([12, 6, 1, 6, 17, 11, 5], [7, 5, 3, 3, 14, 2, 17, 7, 18]),
   ([7, 11, 1, 17, 8, 9, 5, 6], [13, 7, 6, 0, 5, 7, 6, 9, 10, 14]),
   ([5, 7, 0, 13, 14, 11, 11, 4], [12, 5, 12, 1, 6, 11, 7, 11, 16, 3]),
   ([10, 15, 4, 2, 6, 10, 1, 9], [5, 17, 9, 15, 1, 6, 15, 3, 12, 2]),
   ([2, 16, 1, 8, 9, 7, 12, 4], [9, 13, 15, 11, 12, 5, 2, 12, 16, 3]),
   ([9, 12, 8, 11, 18, 12, 13, 13], [12, 1, 0, 17, 14, 6, 16, 16, 1, 5]),
   ([16, 2, 18, 1, 16, 8, 12, 5], [16, 16, 6, 2, 5, 16, 15, 12, 18, 18]),
   ([14, 9, 0, 12, 9, 3, 4, 15], [7, 0, 18, 9, 6, 17, 11, 2, 9, 16]),
   ([4, 1, 3, 6, 2, 11, 18, 1], [1, 5, 8, 7, 15, 6, 14, 14, 3, 15]),
   ([16, 4, 11, 13, 7, 3, 12, 3], [7, 6, 8, 2, 3, 7, 3, 7, 17, 7]),
   ([13, 14, 11, 17, 2, 5, 12, 2], [0, 2, 9, 1, 18, 11, 13, 1, 9, 11]),
   ([6, 6, 12, 3, 16, 12, 7, 1], [4, 8, 8, 2, 2, 10, 3, 0, 1, 15]),
   ([11, 9, 16, 10, 6, 12, 5, 7], [1, 1, 12, 10, 2, 11, 6, 1, 6, 10]),
   ([16, 6, 10, 5, 11, 13, 13, 1], [3, 9, 2, 14, 9, 13, 14, 14, 16, 15])]
-- end tables

variable {S : Type} [CommRing S]

set_option maxHeartbeats 2500000 in
lemma first_eq (t r : S) : surface t r first = norm 7 1 t r 1 := by
  simp only [first,surface,Strip.evaluate,Int.cast_zero,Int.cast_neg,Int.cast_ofNat]
  unfold norm wide det thin
  ring

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4096 in
lemma second_eq (t r : S) : surface t r second = aux .tilt 7 1 t r 1 := by
  simp only [second,surface,Strip.evaluate,Int.cast_neg,Int.cast_ofNat]
  simp only [aux,moving,row4,row5,row6,row7,wide,det,thin]
  ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
lemma checked : verify .tilt 19 first second witnesses=true := by
  decide +kernel

local instance prime : Fact (Nat.Prime 19) := ⟨by decide +kernel⟩

lemma edges : Edges .tilt (7:ZMod 19) 5 18 6 := by
  constructor <;> decide +kernel

theorem excludes {K : Type} [Field K] [CharP K 19] :
    Excludes .tilt (7:K) 19 := by
  have e := edges.map (ZMod.castHom (dvd_refl 19) K)
  simp only [map_ofNat] at e
  exact e.complete (verify_ok checked first_eq second_eq)

end Nineteen
end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
