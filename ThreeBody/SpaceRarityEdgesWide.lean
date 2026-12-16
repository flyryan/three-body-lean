module

public import ThreeBody.SpaceRarityFull

/-! # Localization away from nearly equal and very unequal pairs -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a n d r : ℝ}

lemma Strip.share_floor (h : Strip k t) (g : Point a n t (k*t)) :
    1/50<n := by
  have hh := mul_le_mul_of_nonneg_left h.tilt
    (show 0≤225-525*a by linarith only [g.wide])
  rw [g.equation,share,lt_div_iff₀ h.denom]
  unfold den
  linarith only [hh,h.top,g.mean,mul_nonneg (h.pos.le.trans h.ahead) h.pos.le]

/-- This bound need only localize a global maximum. -/
lemma parameter_bound (hk : 1<k) (hr : 0<r) (j : Room k r t) : k*r^2<1000000 := by
  have h := strip_of_room hk hr j
  have g := point hk hr j
  have hn := h.share_floor g
  have hh := mul_pos (zero_lt_one.trans hk) (sq_pos_of_ne_zero hr.ne')
  have hw : k*r^2/100 <
      278784*meanSq k r t*(k*t)*(4*(k*t)-3*t)^3 := by
    have h₁ := mul_pos hh (sub_pos.mpr (pow_lt_pow_left₀ hn (by norm_num) (by decide : (2:ℕ)≠0)))
    have he := j.equation
    unfold scaleError at he
    linarith only [h₁,congrArg (fun x => k*x) he]
  have hu : 278784*meanSq k r t*(k*t)*(4*(k*t)-3*t)^3 ≤
      278784*(1/32)*(13/40)*(13/10:ℝ)^3 := by
    have := g.mean
    have := h.pos.le.trans h.ahead
    have hl : 0<4*(k*t)-3*t := h.span_pos
    gcongr
    · exact g.wide.le
    · exact h.tilt
    linarith only [h.tilt,h.pos]
  linarith only [hw,hu]

lemma small_split (hk : 1<k) (hu : k≤2) (hr : 0<r) (j : Room k r t) :
    r<1/2 := by
  have h := strip_of_room hk hr j
  have g := point hk hr j
  have hd : k*t≤1/15 := by
    linarith only [h.top,mul_le_mul_of_nonneg_right hu h.pos.le]
  have hn : 2/3<quotient k r t := by
    rw [g.equation,share,lt_div_iff₀ h.denom]
    unfold den
    have hd₀ := h.pos.le.trans h.ahead
    linarith only [mul_nonneg hd₀ g.mean.le,mul_nonneg hd₀ h.pos.le,hd,g.wide,h.top]
  have hw : 278784*meanSq k r t*t*(4*(k*t)-3*t)^3 ≤
      278784*(1/32)*(1/30)*(1/6:ℝ)^3 := by
    have := g.mean
    have := h.pos
    have hl : 0<4*(k*t)-3*t := h.span_pos
    gcongr
    · exact g.wide.le
    · exact h.top
    linarith only [mul_le_mul_of_nonneg_right hu h.pos.le,h.top]
  by_contra! hs
  have hh : 1/3≤quotient k r t*r := by
    rw [show (1:ℝ)/3=2/3*(1/2) by norm_num]
    gcongr
  have he := j.equation
  unfold scaleError at he
  linarith only [hw,he,pow_le_pow_left₀ (by norm_num) hh 2]

lemma peak_trial : feasible 100 (11/14) := by
  have h : Strip 100 (1/400) := by constructor <;> norm_num
  exact h.low_test (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [test,large,small,Locator.det])

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
