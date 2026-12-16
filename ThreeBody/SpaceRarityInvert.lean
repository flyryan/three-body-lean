module

public import ThreeBody.SpaceRarityCard

/-! # Recovering the closed-form coordinates from the implicit curve -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator
variable {k t : ℝ}

/-- The closed form for the two coordinates inverts the two linear
equations on the whole zone. -/
lemma Zone.inverse (h : Zone k t) :
    meanSq k (location k t) t=axis k t ∧
    quotient k (location k t) t=mate k t := by
  have hd : Locator.det k t≠0 :=
    (det_pos h.pos (by linarith only [h.top]) (zero_lt_one.trans h.curve)).ne'
  have he := h.linear
  unfold den at he
  unfold meanSq quotient
  rw [div_eq_iff hd,div_eq_iff hd]
  unfold Locator.large Locator.small Locator.det location press
  constructor
  · linear_combination t*(36-50*t)*he
  linear_combination (150*t-36)*he

lemma Zone.thin (h : Zone k t) : axis k t+t*mate k t<1/36 := by
  have he := h.admissible.offset
  unfold press at he
  have hu : 0<36-150*t := by linarith only [h.top]
  have hb := mul_pos h.pos h.admissible.spread
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [he,h.pos,mul_pos h.pos hb]

lemma Zone.pressure (h : Zone k t) :
    0<location k t ∧ location k t<1 := by
  refine ⟨h.admissible.offset,?_⟩
  have ha : 150*t-36<0 := by linarith only [h.top]
  have hb : 50*t-36<0 := by linarith only [h.top]
  unfold location press
  linarith only [h.pos,mul_neg_of_neg_of_pos ha h.admissible.mean,
    mul_neg_of_neg_of_pos hb (mul_pos h.pos h.admissible.spread)]

lemma Zone.bounds (h : Zone k t) :
    broad.contains (axis k t) ∧ middle.contains t ∧ bearing.contains (k*t) := by
  constructor
  · norm_num [broad,Band.contains,Band.unit]
    constructor <;> linarith only [h.admissible.mean,h.admissible.wide]
  constructor
  · norm_num [middle,Band.contains,Band.unit]
    constructor <;> linarith only [h.lower,h.upper]
  norm_num [bearing,Band.contains,Band.unit]
  constructor <;> linarith only [h.lower,h.ahead,h.tilt]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
