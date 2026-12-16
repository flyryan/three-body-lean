module

public import ThreeBody.SpaceRarityRange

/-! # A lower bound for all divided differences in the wider chart -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

namespace Strip

lemma charge_pos (h : Strip k t) (ha : Positive k t a) :
    0<charge k t a := mul_pos (h.share_pos ha.mean) ha.press

/-- The first share can now have positive slope. The combined
slope still has one strict sign, including divided differences. -/
lemma net_neg (h : Strip k t) (ha : Positive k t a) (hb : b∈Icc 0 (1/32:ℝ)) :
    skew t (k*t)*pressAt k t a + shareAt k t b*slope t (k*t)<0 := by
  have hn := h.share_pos hb
  rcases le_or_gt (skew t (k*t)) 0 with hu|hu
  · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg hu ha.press.le)
      (mul_neg_of_pos_of_neg hn h.slope_neg)
  have hv : slope t (k*t)≤ -31 := by
    unfold slope
    linarith only [h.top,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.pos
      (show 50*t-36<0 by linarith only [h.top])) hu]
  have hp : pressAt k t a<1 := by linarith only [h.pressure ha.mean,h.pos]
  have hl : skew t (k*t)<31*shareAt k t b := by
    have hd := h.denom
    have hm : 0<525*(k*t)-125 := by simpa only [zero_mul] using (lt_div_iff₀ hd).mp hu
    unfold skew shareAt share
    rw [← mul_div_assoc,div_lt_div_iff_of_pos_right hd]
    linarith only [h.tilt,mul_nonneg hm.le hb.1]
  linarith only [hl,mul_lt_mul_of_pos_left hp hu,mul_le_mul_of_nonneg_left hv hn.le]

lemma lower_gap (h : Strip k t) (ha : Positive k t a) (hb : Positive k t b) :
    factor k t < gap k t a b := by
  unfold gap
  linarith only [mul_neg_of_pos_of_neg
    (mul_pos (by norm_num : (0:ℝ)<25) (add_pos (h.charge_pos ha) (h.charge_pos hb))) (h.net_neg ha hb.mean)]

lemma along_sub (h : Strip k t) (a b : ℝ) :
    along k t a-along k t b=(a-b)*gap k t a b := by
  have hc : charge k t a-charge k t b =
      (a-b)*(skew t (k*t)*pressAt k t a+shareAt k t b*slope t (k*t)) := by
    unfold charge
    linear_combination pressAt k t a*h.share_sub a b + shareAt k t b*h.press_sub a b
  rw [along_eq,along_eq,gap]
  linear_combination -25*(charge k t a+charge k t b)*hc

lemma unique (h : Strip k t) (ha : Root k t a) (hb : Root k t b) : a=b := by
  have hg := (h.branch.trans (h.lower_gap ha.toPositive hb.toPositive)).ne'
  have he := h.along_sub a b
  rw [ha.eq,hb.eq,sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hg)

lemma point (h : Strip k t) (ha : Root k t a) : Point a (shareAt k t a) t (k*t) := by
  refine ⟨?_,?_,h.share_pos ha.mean,rfl,ha.press,ha.eq⟩
  · have he := ha.eq
    rw [along_eq,sub_eq_zero] at he
    have hc := h.charge_pos ha.toPositive
    apply pos_of_mul_pos_right _ h.branch.le
    rw [he]
    positivity
  apply ha.mean.2.lt_of_ne
  intro hg
  exact h.end_neg.not_ge (hg ▸ ha.press.le)

end Strip

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
