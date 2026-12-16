module

public import ThreeBody.SpaceRarityJoinSlope
public import ThreeBody.SpaceRarityJoinInputs
public import ThreeBody.SpaceRarityJoin401

/-! # Interval enclosures of all three rational functions at the critical root -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Critical
open Place.Strip

set_option maxRecDepth 8192
set_option maxHeartbeats 2300000

lemma band_S : inCell lower upper denom S W 90938759788113 := by
  unfold inCell
  decide +kernel

lemma band_U : inCell lower upper denom U W 256230660483 := by
  unfold inCell
  decide +kernel

lemma band_V : inCell lower upper denom V W 84025109471666 := by
  unfold inCell
  decide +kernel

variable {r : ℝ}

def coord (p : Row) (r : ℝ) := Place.Strip.evaluate r p / Place.Strip.evaluate r W

lemma in_range (h : Contains lower upper denom r) : (cell 264605465677574).holds r := by
  obtain ⟨_,_,hl,hu⟩ := h
  rw [inside]
  norm_num [upper, lower, denom] at hl hu ⊢
  constructor <;> linarith only [hl,hu]

theorem locate (h : Contains lower upper denom r) :
    0 < Place.Strip.evaluate r W ∧ Pin r (coord S r) (coord U r) (coord V r) :=
  ⟨(cover h band_S).1, in_range h, (cover h band_S).2, (cover h band_U).2, (cover h band_V).2⟩

end Critical

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
