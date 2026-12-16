module

public import ThreeBody.SpaceRaritySlopes

/-! # A single positive root throughout the intervening interval -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set
variable {k t a b : ℝ}

def charge (k t a : ℝ) := shareAt k t a * pressAt k t a

lemma along_eq (k t a : ℝ) : along k t a=factor k t*a-25*charge k t a^2 := by
  unfold charge pressAt along scale factor
  ring

structure Positive (k t a : ℝ) : Prop where
  mean : a ∈ Icc 0 (1/32:ℝ)
  press : 0<pressAt k t a

structure Root (k t a : ℝ) : Prop extends Positive k t a where
  eq : along k t a=0

/-- Cancelling one difference leaves an explicit positive divided difference. -/
def gap (k t a b : ℝ) :=
  factor k t - 25*(charge k t a+charge k t b)*
    (skew t (k*t)*pressAt k t a + shareAt k t b*slope t (k*t))

lemma along_sub (h : Zone k t) (a b : ℝ) :
    along k t a-along k t b=(a-b)*gap k t a b := by
  have hc : charge k t a-charge k t b =
      (a-b)*(skew t (k*t)*pressAt k t a+shareAt k t b*slope t (k*t)) := by
    unfold charge
    linear_combination pressAt k t a*h.share_sub a b + shareAt k t b*h.press_sub a b
  rw [along_eq,along_eq,gap]
  linear_combination -25*(charge k t a+charge k t b)*hc

lemma Positive.charge_pos (ha : Positive k t a) (h : Zone k t) : 0<charge k t a :=
  mul_pos (h.share_pos ha.mean) ha.press

lemma gap_lower (h : Zone k t) (ha : Positive k t a) (hb : Positive k t b) :
    factor k t < gap k t a b := by
  have hp := mul_neg_of_neg_of_pos h.skew_neg ha.press
  have hq := mul_neg_of_pos_of_neg (h.share_pos hb.mean) h.slope_neg
  unfold gap
  linarith only [mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0:ℝ)<25)
    (add_pos (ha.charge_pos h) (hb.charge_pos h))) (add_neg hp hq)]

lemma exists_root (h : Zone k t) : ∃ a, Root k t a := by
  have hp : Continuous (pressAt k t) := by unfold pressAt press shareAt share; fun_prop
  obtain ⟨m,hm,hz⟩ := intermediate_value_Icc' (show (0:ℝ)≤1/32 by norm_num)
    hp.continuousOn (show (0:ℝ)∈Icc _ _ from ⟨h.end_neg.le,h.start_pos.le⟩)
  have hm₀ : 0<m := hm.1.lt_of_ne (fun he => h.start_pos.ne' (he.symm ▸ hz))
  have h₁ : along k t 0<0 := by
    rw [along_eq,mul_zero,zero_sub]
    have hs := mul_pos (h.share_pos (left_mem_Icc.mpr (by norm_num))) h.start_pos
    unfold charge
    exact neg_neg_of_pos (by positivity)
  have h₂ : 0<along k t m := by
    rw [along_eq,charge,hz,mul_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero]
    exact mul_pos h.branch hm₀
  have hc : Continuous (along k t) := by unfold along scale shareAt share press; fun_prop
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hm.1 hc.continuousOn
    (show (0:ℝ)∈Icc _ _ from ⟨h₁.le,h₂.le⟩)
  have hm₁ : a<m := ha.2.lt_of_ne (fun hma => h₂.ne' (hma ▸ he))
  exact ⟨a,⟨⟨⟨ha.1,hm₁.le.trans hm.2⟩,hz ▸ h.press_lt hm₁⟩,he⟩⟩

lemma Root.unique (ha : Root k t a) (hb : Root k t b) (h : Zone k t) : a=b := by
  have hg := (h.branch.trans (gap_lower h ha.toPositive hb.toPositive)).ne'
  have he := along_sub h a b
  rw [ha.eq,hb.eq,sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hg)

lemma Root.point (ha : Root k t a) (h : Zone k t) :
    Point a (shareAt k t a) t (k*t) := by
  refine ⟨?_,?_,h.share_pos ha.mean,rfl,ha.press,ha.eq⟩
  · have he := ha.eq
    rw [along_eq,sub_eq_zero] at he
    have hc := ha.toPositive.charge_pos h
    apply pos_of_mul_pos_right _ h.branch.le
    rw [he]
    positivity
  apply ha.mean.2.lt_of_ne
  intro hg
  exact h.end_neg.not_ge (hg ▸ ha.press.le)

/-- The positive root chosen throughout the zone, even between
exceptional parameter values. -/
def axis (k t : ℝ) : ℝ := by
  classical
  exact if h : Zone k t then (exists_root h).choose else 0

lemma Zone.root (h : Zone k t) : Root k t (axis k t) := by
  rw [axis,dite_eq_left h]
  exact (exists_root h).choose_spec

lemma Point.root {n : ℝ} (h : Point a n t (k*t)) : Root k t a := by
  have he := h.equation
  subst n
  exact ⟨⟨⟨h.mean.le,h.wide.le⟩,h.offset⟩,h.mass⟩

lemma Point.axis_eq {n : ℝ} (ha : Point a n t (k*t)) (h : Zone k t) : axis k t=a :=
  h.root.unique ha.root h

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
