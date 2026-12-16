module

public import ThreeBody.SpaceRarityEnergyRow

/-! # A regular expression for the speed constraint -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

def spanAt (k t : ℝ) := 4*(k*t)-3*t
def fractionAt (k : ℝ) := (k-1)/(4*k-3)
def radical (k t : ℝ) := Real.sqrt (gapRate k t / spanAt k t)

/-- Multiplication of both terms of the feasibility test by 5808
removes the large denominator. Replacing the square root of the
mean using the scale equation keeps the derivative bounded. -/
def speedCost (k t : ℝ) :=
  5*fractionAt k*pressureAt k t*(11+pressureAt k t)*gapRate k t*radical k t
def surplus (k t : ℝ) := 5808*yieldRate k t-speedCost k t

lemma Strip.span_pos (h : Strip k t) : 0<spanAt k t := by
  unfold spanAt
  linarith only [h.ahead,h.pos]

lemma Strip.fraction (h : Strip k t) : fractionAt k * spanAt k t = k*t-t := by
  have hv : 0<4*k-3 := by linarith only [h.curve]
  unfold fractionAt spanAt
  rw [div_mul_eq_mul_div,div_eq_iff hv.ne']
  ring

lemma Domain.base_pos (h : Domain k t) : 0<gapRate k t / spanAt k t :=
  div_pos h.admissible.spread h.span_pos

lemma Domain.radical_pos (h : Domain k t) : 0<radical k t := Real.sqrt_pos.mpr h.base_pos

lemma Domain.radical_sq (h : Domain k t) : radical k t^2=gapRate k t/spanAt k t :=
  Real.sq_sqrt h.base_pos.le

lemma Domain.cost_pos (h : Domain k t) : 0<speedCost k t := by
  have hu : 0<pressureAt k t := h.admissible.offset
  have hn := h.admissible.spread
  have hr := h.radical_pos
  have hq : 0<fractionAt k :=
    div_pos (sub_pos.mpr h.curve) (by linarith only [h.curve])
  unfold speedCost
  positivity

lemma Domain.cost_sq (h : Domain k t) : speedCost k t ^ 2 =
    5808^2*((1+pressureAt k t/11)^2*(k*t-t)^2*track k t*t*gapRate k t) := by
  have hb := h.balance
  have hc := h.span_pos
  change 278784*t*spanAt k t^3*track k t=_ at hb
  rw [speedCost,mul_pow,h.radical_sq,← h.fraction]
  field_simp
  linear_combination -121*fractionAt k^2*(11+pressureAt k t)^2*gapRate k t*hb

theorem Domain.fit (h : Domain k t) :
    Fit (track k t) (gapRate k t) t (k*t) ↔ 0≤surplus k t := by
  have hv := h.cost_pos
  have hs := h.cost_sq
  have hy : Narrow.P3 (track k t) (gapRate k t) t (k*t) = yieldRate k t*7082460 := by
    rw [yieldRate,div_mul_cancel₀ _ (by norm_num)]
  rw [Fit,surplus]
  change 0≤_ ∧ (1+pressureAt k t/11)^2*(k*t-t)^2*track k t*t*gapRate k t ≤
    yieldRate k t^2 ↔ _
  constructor
  · rintro ⟨hp,hq⟩
    by_contra! hn
    have hx := mul_neg_of_neg_of_pos hn
      (show 0<5808*yieldRate k t+speedCost k t by linarith only [hp,hy,hv])
    linarith only [hs,hq,hx]
  intro hp
  have hx := mul_nonneg hp
    (show 0≤5808*yieldRate k t+speedCost k t by linarith only [hp,hv])
  exact ⟨by linarith only [hp,hv,hy], by linarith only [hx,hs]⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
