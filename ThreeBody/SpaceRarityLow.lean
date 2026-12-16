module

public import ThreeBody.SpaceRarityTwoRoots

/-! # Three distinct exceptional ratios on the first range -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

/-- A middle exceptional ratio of order 19 flanked by two of order 20. -/
def ThreeAt (k : ℝ) := ∃ a b c : ℝ, a<b ∧ b<c ∧ ListAt k {b} {a,c}

/-- Two exceptional ratios, both of order 20. -/
def TwoAt (k : ℝ) := ∃ a b : ℝ, a<b ∧ ListAt k ∅ {a,b}

/-- A single exceptional ratio of order 20. -/
def OneAt (k : ℝ) := ∃ a : ℝ, ListAt k ∅ {a}

namespace Arc
open Set
variable {k t : ℝ}

lemma alt_upper (hk : 1<k) (hh : k≤19/2) :
    ∃ b : ℝ, 19/2048<b ∧ Zone k b ∧ 0<U k b := by
  by_cases he : k*(29/2048)≤7/64
  · have hz : Zone k (29/2048) := ⟨hk,by norm_num,le_rfl,he⟩
    exact ⟨29/2048,by norm_num,hz,hz.ends hh (.inr (.inl rfl))⟩
  have hp := zero_lt_one.trans hk
  have hi : 19/2048<(7/64)/k := (lt_div_iff₀ hp).mpr (by linarith only [hh])
  have hj : (7/64)/k≤29/2048 := (div_le_iff₀ hp).mpr (by linarith only [he])
  have hu : k*((7/64)/k)=7/64 := mul_div_cancel₀ _ hp.ne'
  have hz : Zone k ((7/64)/k) := ⟨hk,by linarith only [hi],hj,hu.le⟩
  exact ⟨_,hi,hz,hz.ends hh (.inr (.inr hu))⟩

theorem low_three (hk : 1<k) (hh : k≤19/2) : ThreeAt k := by
  have h₀ : Zone k (1/256) := ⟨hk,le_rfl,by norm_num,by linarith only [hh]⟩
  have h₁ : Zone k (15/2048) := ⟨hk,by norm_num,by norm_num,by linarith only [hh]⟩
  have h₂ : Zone k (19/2048) := ⟨hk,by norm_num,by norm_num,by linarith only [hh]⟩
  obtain ⟨b,hb,hz,hr⟩ := alt_upper hk hh
  obtain ⟨v,hv,hv'⟩ := falls_through slide h₁ h₂ (by norm_num)
    (h₁.starts (by linarith only [hh]) rfl) (h₂.finishes hh rfl)
  have ht := Ioo_subset_Icc_self hv
  have hn := (hv'.1.before hh ht hv'.2).1
  have hi : v∈Ioo (1/256) b := ⟨by linarith only [hv.1],hv.2.trans hb⟩
  obtain ⟨x,hx,y,hy,hl,hu⟩ := straddle h₀ hz hi (h₀.ends hh (.inl rfl)) hr hn
  have ha := span hh hv' hu ht hy.1
  have hc := hl.1.reverse hv'.1 hx.2 (.inl hv.2.le)
  exact ⟨_,_,_,ha,hc,triplet hl hu hv' hx.2 hy.1 hn ha hc⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
