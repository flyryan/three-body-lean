module

public import ThreeBody.SpaceRarityEnergy

/-! # Monotonicity on the admissible part of a fiber -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Locator
variable {k r t : ℝ}

/-- The positive exterior ratio bounds the parameter before applying
either exceptional equation. -/
lemma pressure_bound (hk : 0<k) (h : Room k r t) : r<1-30*t := by
  have hd := Locator.det_pos h.time h.early hk
  have hp := (Locator.parts (r:=r) hd.ne').1
  have hb : 0<diffSq k r t := by
    rw [square]
    exact mul_pos h.time h.spread
  unfold Frame.pressure at hp
  linarith only [hp,
    mul_neg_of_pos_of_neg h.center (show 150*t-36<0 by linarith only [h.early]),
    mul_neg_of_pos_of_neg hb (show 50*t-36<0 by linarith only [h.early])]

def spread (r t d : ℝ) := 2575-7500*t-(7575-18000*t)*d+(125-525*d)*r

lemma spread_eq (h : Room k r t) (hk : 0<k) :
    spread r t (k*t) = quotient k r t*Locator.det k t := by
  rw [quotient,div_mul_cancel₀ _ (Locator.det_pos h.time h.early hk).ne']
  unfold spread small
  ring

lemma angle_le (ht : 0<t) (he : t≤1/30) (hr : 0<r) {d : ℝ}
    (h : 0<spread r t d) : d<3/8 := by
  by_contra! hd
  have hm : 0<7575-18000*t := by linarith only [he]
  have hh : 125-525*d≤0 := by linarith only [hd]
  unfold spread at h
  linarith only [h,ht,mul_le_mul_of_nonneg_left hd hm.le,
    mul_nonpos_of_nonpos_of_nonneg hh hr.le]

lemma angle_ge (ht : 0<t) (hr : 0<r) (hu : r<1-30*t) {d : ℝ}
    (h : spread r t d + (125-525*d)*r ≤ 0) : 8/25≤d := by
  by_contra! hd
  have hm : 0<7575-18000*t := by linarith only [hu,hr]
  unfold spread at h
  linarith only [h,hu,ht,mul_le_mul_of_nonneg_left hd.le hm.le,
    mul_le_mul_of_nonneg_right hd.le hr.le]

lemma spread_pos (hk : 0<k) (h : Room k r t) : 0<spread r t (k*t) := by
  rw [spread_eq h hk]
  exact mul_pos h.spread (Locator.det_pos h.time h.early hk)

/-- Strictly positive derivative of r times the numerator of the
spread, on the entire feasible set. -/
theorem slope_pos (hk : 0<k) (hr : 0<r) (h : Room k r t) :
    0<spread r t (k*t)+(125-525*(k*t))*r := by
  have hu := pressure_bound hk h
  have he : t≤1/30 := by linarith only [hr,hu]
  have hf := angle_le h.time he hr (spread_pos hk h)
  by_contra! hn
  have hd := angle_ge h.time hr hu hn
  have hw : 2000≤Locator.det k t := by
    unfold Locator.det
    have ht := h.time
    nlinarith only [ht,he,mul_le_mul_of_nonneg_right he ht.le,
      show 0≤k*t^3 by positivity]
  rw [spread_eq h hk] at hn
  have hc : 2000*quotient k r t ≤ 72*(1-30*t) := by
    linarith only [hn,hu,hr,mul_le_mul_of_nonneg_left hw h.spread.le,
      mul_le_mul_of_nonneg_right hf.le hr.le]
  have := Capacity.impossible h.time he hd hf.le h.spread hc h.center
  have hz := h.motion
  unfold pace at hz
  linarith only [hz,this]

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
