module

public import ThreeBody.SpaceRarityFit

/-! # Monotonicity in the exterior ratio and interpolation to an earlier parameter -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

namespace Strip

lemma small_pos (h : Strip k t) (hr : 0≤r) (hu : r≤1) : 0<small k r t := by
  have hl := mul_le_mul_of_nonneg_left h.tilt
    (show 0≤7575+525*r-18000*t by linarith only [h.top,hr])
  unfold small
  linarith only [hl,hu,h.top]

lemma increasing (h : Strip k t) (hr : 0≤r) (hs : r<s) (hu : s≤1-30*t) :
    small k r t*r < small k s t*s := by
  have hl := mul_le_mul_of_nonneg_left h.tilt
    (show 0≤7575+525*(s+r)-18000*t by linarith only [h.top,hr,hs])
  have hp : 0<2575+125*(s+r)-(525*(s+r)+7575)*(k*t)-7500*t+18000*(k*t)*t := by
    linarith only [hl,hu,hs,h.pos]
  unfold small
  linarith only [mul_pos (sub_pos.mpr hs) hp]

lemma test_sub (h : Strip k t) (hr : 0≤r) (hs : r<s) (hu : s≤1-30*t) :
    test k s t < test k r t := by
  have he : large k r t-large k s t=(s-r)*den t (k*t) := by unfold large den; ring
  have ha := he.trans_gt (mul_pos (sub_pos.mpr hs) h.denom)
  have hu' : 0<278784*(4*k-3)^3*t^4*Locator.det k t := by
    have := h.determinant
    have := h.pos
    have : 0<4*k-3 := by linarith only [h.curve]
    positivity
  have hm := h.increasing hr hs hu
  have hv := mul_nonneg (h.small_pos hr (by linarith only [hs,hu,h.pos])).le hr
  have hl := mul_pos (sub_pos.mpr hm) (add_pos_of_pos_of_nonneg (hv.trans_lt hm) hv)
  unfold test
  linarith only [mul_pos hu' ha,hl]

lemma evaluation (h : Strip k t) (hr : 0<r) (hu : r≤1) (hf : test k r t=0) :
    Point (meanSq k r t) (quotient k r t) t (k*t) ∧ press (meanSq k r t) (quotient k r t) t=r := by
  have hd := h.determinant
  have hn := div_pos (h.small_pos hr.le hu) hd
  change 0<quotient k r t at hn
  have he := (mul_eq_zero.mp ((scale_formula k r t hd.ne').trans hf)).resolve_right
    (pow_ne_zero 2 hd.ne')
  have ha : 0<meanSq k r t := by
    have hi : 0<factor k t * meanSq k r t := by
      have ho : 0<25*(quotient k r t*r)^2 := by positivity
      unfold scaleError at he
      unfold factor
      linarith only [ho,he]
    exact pos_of_mul_pos_right hi h.branch.le
  obtain ⟨hp,hq⟩ := Locator.parts (r:=r) hd.ne'
  rw [square] at hp hq
  have hl : press (meanSq k r t) (quotient k r t) t=r := by
    unfold Frame.pressure at hp
    unfold press
    linear_combination hp
  refine ⟨⟨ha,?_,hn,?_,hl.symm ▸ hr,?_⟩,hl⟩
  · linarith only [h.thin hn (hl.symm ▸ hr),mul_pos h.pos hn]
  · unfold Frame.balance at hq
    apply (eq_div_iff h.denom.ne').mpr
    apply mul_left_cancel₀ h.pos.ne'
    unfold den
    linear_combination -hq
  rw [scale,hl]
  exact he

end Strip

lemma zero_test (k : ℝ) (hr : 0<r) : test k r 0<0 := by
  simp only [test,small,mul_zero,zero_pow (by decide : (2:ℕ)≠0),zero_pow (by decide : (4:ℕ)≠0),
    zero_mul,zero_sub,sub_zero,add_zero]
  exact neg_neg_of_pos (by positivity)

lemma reach_test (h : Strip k t) (hr : 0<r) (he : 0≤test k r t) :
    ∃ u ∈ Ioc 0 t, test k r u=0 := by
  have hc : Continuous (test k r) := by unfold test large small Locator.det; fun_prop
  obtain ⟨u,hu,hf⟩ := intermediate_value_Icc h.pos.le hc.continuousOn
    (show (0:ℝ)∈Icc _ _ from ⟨(zero_test k hr).le,he⟩)
  exact ⟨u,⟨hu.1.lt_of_ne (fun hz => (zero_test k hr).ne (hz.symm ▸ hf)),hu.2⟩,hf⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
