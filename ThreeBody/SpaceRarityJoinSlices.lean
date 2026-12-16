module

public import ThreeBody.SpaceRarityJoinLength
public import ThreeBody.SpaceRarityJoinTable8

/-! # Local lower bounds for the common moduli -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open TestZero Dataset

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def slice0 := places0++places1

lemma bits0 : 2^16072000 ≤ dataSet.joint (slice0) := by
  decide +kernel

def slice1 := places2++places3

lemma bits1 : 2^16072000 ≤ dataSet.joint (slice1) := by
  decide +kernel

def slice2 := places4++places5

lemma bits2 : 2^16072000 ≤ dataSet.joint (slice2) := by
  decide +kernel

def slice3 := places6++places7

lemma bits3 : 2^16072000 ≤ dataSet.joint (slice3) := by
  decide +kernel

def slice4 := places8++places9

lemma bits4 : 2^16072000 ≤ dataSet.joint (slice4) := by
  decide +kernel

def slice5 := places10++places11

lemma bits5 : 2^16072000 ≤ dataSet.joint (slice5) := by
  decide +kernel

def slice6 := places12++places13

lemma bits6 : 2^16072000 ≤ dataSet.joint (slice6) := by
  decide +kernel

def slice7 := places14++places15

lemma bits7 : 2^16072000 ≤ dataSet.joint (slice7) := by
  decide +kernel

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
