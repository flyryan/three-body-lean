module

public import ThreeBody.SpaceRarityGraph

/-! # Two strictly decreasing affine coordinates on the restricted interval -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set

def skew (t d : ℝ) := (525*d-125)/den t d
def slope (t d : ℝ) := 150*t-36+t*(50*t-36)*skew t d
def shareAt (k t a : ℝ) := share a t (k*t)
def pressAt (k t a : ℝ) := press a (shareAt k t a) t
def factor (k t : ℝ) := 278784*t*(4*(k*t)-3*t)^3
def along (k t a : ℝ) := scale a (shareAt k t a) t (k*t)

variable {k t a b : ℝ}

namespace Zone

lemma pos (h : Zone k t) : 0<t := by linarith only [h.lower]

lemma top (h : Zone k t) : t<1/64 := by linarith only [h.upper]

lemma ahead (h : Zone k t) : t≤k*t := le_mul_of_one_le_left h.pos.le h.curve.le

lemma denom (h : Zone k t) : 0<den t (k*t) :=
  den_pos h.pos (by linarith only [h.tilt])

lemma branch (h : Zone k t) : 0<factor k t := by
  have ht := h.pos
  have : 0<4*(k*t)-3*t := by linarith only [ht,h.ahead]
  unfold factor
  positivity

lemma skew_neg (h : Zone k t) : skew t (k*t)<0 := by
  exact div_neg_of_neg_of_pos (by linarith only [h.tilt]) h.denom

lemma slope_neg (h : Zone k t) : slope t (k*t)<0 := by
  have hp := h.denom
  have hc := Locator.det_pos h.pos (by linarith only [h.top]) (zero_lt_one.trans h.curve)
  have he : slope t (k*t)*den t (k*t) = -Locator.det k t := by
    have he : skew t (k*t)*den t (k*t) = 525*(k*t)-125 := div_mul_cancel₀ _ hp.ne'
    unfold slope Locator.det
    unfold den at he ⊢
    linear_combination t*(50*t-36)*he
  apply neg_of_mul_neg_left _ hp.le
  rw [he]
  exact neg_neg_of_pos hc

lemma share_pos (h : Zone k t) (ha : a∈Icc 0 (1/32:ℝ)) : 0<shareAt k t a := by
  apply div_pos _ h.denom
  have hh := mul_nonneg (h.pos.le.trans h.ahead) ha.1
  linarith only [hh,ha.2,h.tilt]

lemma start_pos (h : Zone k t) : 0<pressAt k t 0 := by
  have hd := h.denom
  have he : pressAt k t 0 * den t (k*t) =
      63-4215*t+(7575*k*t-7500*t)*t+4500*(k*t)*t^2 := by
    have he : shareAt k t 0*den t (k*t) = (525*(k*t)-125)*0-225*(k*t)+75 :=
      div_mul_cancel₀ _ hd.ne'
    unfold pressAt press
    unfold den at he ⊢
    linear_combination t*(50*t-36)*he
  apply pos_of_mul_pos_left _ hd.le
  rw [he]
  have ht := h.pos
  have hk := zero_lt_one.trans h.curve
  have hu : 0<63-4215*t := by linarith only [h.upper]
  have hv : 0<7575*k*t-7500*t := by linarith only [h.ahead,ht]
  positivity

lemma end_neg (h : Zone k t) : pressAt k t (1/32)<0 := by
  have hn := h.share_pos (right_mem_Icc.mpr (by norm_num))
  have ht := h.pos
  unfold pressAt press
  linarith only [ht,mul_neg_of_neg_of_pos (show 50*t-36<0 by linarith only [h.top])
    (mul_pos ht hn)]

lemma share_sub (h : Zone k t) (a b : ℝ) :
    shareAt k t a-shareAt k t b=(a-b)*skew t (k*t) := by
  have hd := h.denom
  unfold shareAt share skew
  field_simp
  ring

lemma press_sub (h : Zone k t) (a b : ℝ) :
    pressAt k t a-pressAt k t b=(a-b)*slope t (k*t) := by
  unfold pressAt press slope
  linear_combination t*(50*t-36)*h.share_sub a b

lemma press_lt (h : Zone k t) (ha : a<b) :
    pressAt k t b<pressAt k t a := by
  apply sub_neg.mp
  rw [h.press_sub]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) h.slope_neg

lemma share_lt (h : Zone k t) (ha : a<b) :
    shareAt k t b<shareAt k t a := by
  apply sub_neg.mp
  rw [h.share_sub]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr ha) h.skew_neg

end Zone
end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
