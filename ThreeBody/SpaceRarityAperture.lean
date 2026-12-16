module

public import ThreeBody.SpaceRaritySupport

/-! # Uniform starting points for both parts of the chart -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

lemma Strip.high_domain (h : Strip k t) (hk : 11≤k) : Domain k t := by
  have hd := h.denom
  refine ⟨h,?_⟩
  have he : pressAt k t 0 * den t (k*t) =
      63-4215*t+(7575*k*t-7500*t)*t+4500*(k*t)*t^2 := by
    have he : shareAt k t 0*den t (k*t) = (525*(k*t)-125)*0-225*(k*t)+75 :=
      div_mul_cancel₀ _ hd.ne'
    unfold pressAt press
    unfold den at he ⊢
    linear_combination t*(50*t-36)*he
  apply pos_of_mul_pos_left _ hd.le
  rw [he]
  have hh : 0≤4500*(k*t)*t^2 := by
    have := h.pos
    have : 0<k := zero_lt_one.trans h.curve
    positivity
  linarith only [hh,mul_le_mul_of_nonneg_right hk (sq_nonneg t),
    sq_nonneg (151650*t-4215)]

/-- On this interval of curvatures, the low part covers all high
points. This matters because the positive branch need not be connected. -/
lemma common_parameter (hk : 9≤k) (hu : k≤11) :
    Strip k (1/100) ∧ k*(1/100)≤1/4 ∧ 0<test k (1/6) (1/100) := by
  have h : Strip k (1/100) := by
    constructor <;> linarith only [hk,hu]
  refine ⟨h,by linarith only [hu],?_⟩
  have hb := h.small_pos (r:=1/6) (by norm_num) (by norm_num)
  have h₁ : small k (1/6) (1/100)≤1860 := by unfold small; linarith only [hk]
  have h₂ : 33≤4*k-3 := by linarith only [hk]
  have h₃ : 15≤large k (1/6) (1/100) := by unfold large; linarith only [hk]
  have h₄ : 2250≤Locator.det k (1/100) := by unfold Locator.det; linarith only [hk]
  have hh : (0:ℝ)<278784*33^3*(1/100)^4*15*2250 - 25*1860^2*(1/6)^2 := by norm_num
  refine hh.trans_le (sub_le_sub ?_ ?_)
  · gcongr
  gcongr

lemma Strip.test_positive (h : Strip k t) (h₀ : 0<large k 0 t) : 0<test k 0 t := by
  rw [test,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero]
  have h₁ := h.pos
  have h₂ := h.determinant
  have : 0<4*k-3 := by linarith only [h.curve]
  positivity

/-- Arbitrarily small positive parameters in the safe region give a
strictly positive trial at zero offset, for every unequal split. -/
lemma trial_positive (hk : 1<k) :
    ∃ t, Strip k t ∧ k*t<1/4 ∧ 0<test k 0 t := by
  have ht : 0<k := zero_lt_one.trans hk
  let t := 1/(128*k)
  have ht₀ : 0<t := by unfold t; positivity
  have h₀ : k*t=1/128 := by unfold t; field_simp
  have hu : t≤k*t := le_mul_of_one_le_left ht₀.le hk.le
  have h : Strip k t := ⟨hk,ht₀,by linarith only [hu,h₀],by linarith only [h₀]⟩
  refine ⟨t,h,by linarith only [h₀],h.test_positive ?_⟩
  have hh : 0<4500*k*t^3 := by positivity
  have hp := mul_nonneg (show 0≤7575*k-7500 by linarith only [hk]) (sq_nonneg t)
  unfold large
  linarith only [hu,h₀,hh,hp]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
