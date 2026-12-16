module

public import ThreeBody.SpaceRarityCharge

/-! # The positive branch of the scale equation -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}

/-- The open sign condition at zero is necessary and sufficient for
an interior solution of the scale equation with positive offset. -/
structure Domain (k t : ℝ) : Prop extends Strip k t where
  start_pos : 0<pressAt k t 0

lemma Strip.domain (h : Strip k t) (ha : Root k t a) : Domain k t :=
  ⟨h,ha.press.trans (h.press_lt (h.point ha).mean)⟩

namespace Domain

lemma exists_root (h : Domain k t) : ∃ a, Root k t a := by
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

end Domain

def track (k t : ℝ) : ℝ := by
  classical
  exact if h : Domain k t then h.exists_root.choose else 0

def gapRate (k t : ℝ) := shareAt k t (track k t)
def pressureAt (k t : ℝ) := pressAt k t (track k t)
def trackRate (k t : ℝ) := rate (track k t) (gapRate k t) (pressureAt k t) t (k*t)

namespace Domain

lemma root (h : Domain k t) : Root k t (track k t) := by
  rw [track,dite_eq_left h]
  exact h.exists_root.choose_spec

lemma admissible (h : Domain k t) : Point (track k t) (gapRate k t) t (k*t) :=
  h.point h.root

lemma linear (h : Domain k t) :
    den t (k*t)*gapRate k t=(525*(k*t)-125)*track k t-225*(k*t)+75 :=
  mul_div_cancel₀ _ h.denom.ne'

lemma balance (h : Domain k t) :
    factor k t*track k t=25*(gapRate k t * pressureAt k t)^2 :=
  sub_eq_zero.mp ((along_eq _ _ _).symm.trans h.root.eq)

lemma track_eq (h : Domain k t) (g : Point a n t (k*t)) : track k t=a :=
  h.unique h.root g.root

lemma pressure_eq (h : Domain k t) (g : Point a n t (k*t)) :
    pressureAt k t=press a n t := by
  rw [pressureAt,h.track_eq g,pressAt,g.equation]
  rfl

end Domain

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
