module

public import ThreeBody.SpaceRarityTrial

/-! # Order in the offset and exclusion beyond the comparison interval -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Locator
variable {r s t : ℝ}

lemma large_anti (h : r≤s) (ht : t∈Icc 0 (1/30:ℝ)) :
    Locator.large K s t ≤ Locator.large K r t := by
  have ht₂ := pow_le_pow_left₀ ht.1 ht.2 2
  have hp : 0≤63+375*t-525*K*t^2 := by
    unfold K
    linarith only [ht₂,ht.1]
  unfold Locator.large
  linear_combination mul_nonneg (sub_nonneg.mpr h) hp

lemma antitone (hr : 0≤r) (hs : s≤1) (h : r≤s) (ht : 0<t) (hu : t≤stop) :
    F s t≤F r t := by
  have hd := det_pos ht (hu.trans_lt small_time) pos
  have hh := ample ⟨hr,h.trans hs⟩ ⟨ht.le,hu⟩
  have hpos : 0<Locator.small K r t := by
    have he := hh.1
    rw [Locator.quotient,lt_div_iff₀ hd,zero_mul] at he
    exact he
  have hle : Locator.small K r t ≤ Locator.small K s t := by
    have hp : 0≤125-525*K*t := by unfold K; unfold stop at hu; linarith only [hu]
    unfold Locator.small
    linear_combination mul_nonneg (sub_nonneg.mpr h) hp
  have hl := large_anti h ⟨ht.le,hu.trans (by norm_num [stop])⟩
  have hk : 0<4*K-3 := by linarith only [high]
  unfold F Locator.test
  refine sub_le_sub (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl (by positivity)) hd.le) ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hle _) (by norm_num))
    (pow_le_pow_left₀ hr h _) (sq_nonneg _) (by positivity)

lemma excluded (hr : 19/100≤r) (ht : stop≤t) (hu : t≤1/30) :
    Locator.large K r t<0 := by
  have hp := tpos.trans_le ht
  have he := large_anti hr ⟨hp.le,hu⟩
  suffices Locator.large K (19/100) t<0 from he.trans_lt this
  have h₁ : 0≤(t-stop)*(1/30-t) := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
  have h₂ : 0≤t*((t-stop)*(1/30-t)) := mul_nonneg hp.le h₁
  unfold Locator.large K
  unfold stop at h₁ h₂ ht
  linarith only [h₂,h₁,ht]

lemma cutoff (hr : 19/100≤r) (h : Room K r t) : t<stop := by
  have h₀ : 0<r := by linarith only [hr]
  have hu := (Arc.in_box high h₀ h).1
  have hx : 0<Locator.large K r t := by
    have he := h.center
    rw [meanSq,lt_div_iff₀ (det_pos h.time h.early pos),zero_mul] at he
    exact he
  exact lt_of_not_ge (fun hn => hx.not_ge (excluded hr hn hu).le)

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
