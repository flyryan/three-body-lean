module

public import ThreeBody.SpaceRarityFraction

/-! # The exceptional sets for every real lighter-mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

/-- For fixed lighter masses the count is determined by their smaller
share. Both endpoint conventions are part of the statement. -/
structure Splits (x y : ℝ) : Prop where
  first : 41668172271/100000000000<x ∧ x<41668172272/100000000000
  second : 41873980355/100000000000<y ∧ y<41873980358/100000000000
  three : ∀ {b c : ℝ}, 0<b → 0<c → lighter b c<x → ThreeAt (parameter b c)
  two : ∀ {b c : ℝ}, 0<b → 0<c → x≤lighter b c → lighter b c<y → TwoAt (parameter b c)
  one : ∀ {b c : ℝ}, 0<b → 0<c → lighter b c=y → OneAt (parameter b c)
  none : ∀ {b c : ℝ}, 0<b → 0<c → y<lighter b c → ListAt (parameter b c) ∅ ∅

open Rarity.Arc in
theorem splits : ∃ x y : ℝ, Splits x y := by
  obtain ⟨r,h⟩ := crossing_exists
  obtain ⟨s,g⟩ := fold_exists
  have hr : 1<r := by linarith only [h.lower]
  have hs := hr.trans (h.first g)
  refine ⟨_,_,h.percent,g.percent,?_,?_,?_,?_⟩
  · intro b c hb hc ht
    have hn : b≠c := by
      rintro rfl
      rw [equal_share hb] at ht
      exact (share_half hr).not_gt ht
    exact three_at h (unequal hb hc hn) ((split_cmp hb hc hn hr).1.mp ht)
  · intro b c hb hc hl hu
    have hn : b≠c := by
      rintro rfl
      rw [equal_share hb] at hu
      exact (share_half hs).not_gt hu
    exact two_at h g (le_of_not_gt (fun he => hl.not_gt ((split_cmp hb hc hn hr).1.mpr he)))
      ((split_cmp hb hc hn hs).1.mp hu)
  · intro b c hb hc he
    have hn : b≠c := by
      rintro rfl
      rw [equal_share hb] at he
      exact (share_half hs).ne' he
    rw [(split_cmp hb hc hn hs).2.1.mp he]
    exact one_at g
  intro b c hb hc ht
  by_cases hn : b=c
  · subst c
    exact none_left (by simp [parameter])
  exact none_after g ((split_cmp hb hc hn hs).2.2.mp ht)

namespace Splits
variable {x y : ℝ}

lemma bounds (h : Splits x y) : 0<x ∧ x<y ∧ y<1/2 := by
  constructor
  · linarith only [h.first.1]
  exact ⟨by linarith only [h.first.2,h.second.1],by linarith only [h.second.2]⟩

lemma original (h : Splits x y) : ThreeAt (parameter 41 59) :=
  h.three (by norm_num) (by norm_num) (by
    norm_num [lighter]
    linarith only [h.first.1])

end Splits

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
