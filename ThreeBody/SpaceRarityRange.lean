module

public import ThreeBody.SpaceRarityRates

/-! # The wider interval for a first ambiguity -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

/-- This strip will contain all the feasible double solutions.
Unlike the narrower sign tests, it includes the speed boundary. -/
structure Strip (k t : ℝ) : Prop where
  curve : 1<k
  pos : 0<t
  top : t≤1/30
  tilt : k*t≤13/40

namespace Strip

lemma early (h : Strip k t) : t<1/16 := by linarith only [h.top]

lemma ahead (h : Strip k t) : t≤k*t := le_mul_of_one_le_left h.pos.le h.curve.le

lemma denom (h : Strip k t) : 0<den t (k*t) :=
  den_pos h.pos (by linarith only [h.tilt])

lemma determinant (h : Strip k t) : 0<Locator.det k t :=
  det_pos h.pos h.early (zero_lt_one.trans h.curve)

lemma branch (h : Strip k t) : 0<factor k t := by
  have ht := h.pos
  have : 0<4*(k*t)-3*t := by linarith only [ht,h.ahead]
  unfold factor
  positivity

lemma lower (h : Strip k t) (hu : 0<a) (ha : a≤t) : Strip k a :=
  ⟨h.curve, hu, ha.trans h.top,
    (mul_le_mul_of_nonneg_left ha (zero_lt_one.trans h.curve).le).trans h.tilt⟩

lemma slope_neg (h : Strip k t) : slope t (k*t)<0 := by
  have hp := h.denom
  have he : slope t (k*t)*den t (k*t) = -Locator.det k t := by
    have he : skew t (k*t)*den t (k*t) = 525*(k*t)-125 := div_mul_cancel₀ _ hp.ne'
    unfold slope Locator.det
    unfold den at he ⊢
    linear_combination t*(50*t-36)*he
  exact neg_of_mul_neg_left (he.trans_lt (neg_neg_of_pos h.determinant)) hp.le

lemma share_pos (h : Strip k t) (ha : a∈Icc 0 (1/32:ℝ)) : 0<shareAt k t a := by
  apply div_pos _ h.denom
  have hh := mul_le_mul_of_nonneg_left h.tilt
    (show 0≤225-525*a by linarith only [ha.2])
  linarith only [hh,ha.1]

lemma share_sub (h : Strip k t) (a b : ℝ) :
    shareAt k t a-shareAt k t b=(a-b)*skew t (k*t) := by
  have hd := h.denom
  unfold shareAt share skew
  field_simp
  ring

lemma press_sub (h : Strip k t) (a b : ℝ) :
    pressAt k t a-pressAt k t b=(a-b)*slope t (k*t) := by
  unfold pressAt press slope
  linear_combination t*(50*t-36)*h.share_sub a b

lemma press_lt (h : Strip k t) (ha : a<b) :
    pressAt k t b<pressAt k t a := by
  rw [← sub_neg,h.press_sub]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) h.slope_neg

lemma pressure (h : Strip k t) (ha : a∈Icc 0 (1/32:ℝ)) :
    pressAt k t a<1-30*t := by
  unfold pressAt press
  linarith only [mul_nonpos_of_nonneg_of_nonpos ha.1 (show 150*t-36≤0 by linarith only [h.top]),
    mul_neg_of_pos_of_neg (mul_pos h.pos (h.share_pos ha))
      (show 50*t-36<0 by linarith only [h.top])]

lemma end_neg (h : Strip k t) : pressAt k t (1/32)<0 := by
  have hn := h.share_pos (right_mem_Icc.mpr (by norm_num))
  have ht := h.pos
  unfold pressAt press
  linarith only [ht,mul_neg_of_neg_of_pos (show 50*t-36<0 by linarith only [h.top])
    (mul_pos ht hn)]

end Strip

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
