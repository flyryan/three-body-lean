module

public import ThreeBody.SpaceRarityCross

/-! # Each declining zero is unique and there is at most one turn -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set
variable {k a b c : ℝ}

lemma Interior.between (ha : Interior k a) (hb : Interior k b)
    {x : ℝ} (hx : x∈Icc a b) : Interior k x := by
  rcases hx.1.eq_or_lt with h|h
  · exact h ▸ ha
  rcases hx.2.eq_or_lt with g|g
  · exact g.symm ▸ hb
  exact ha.toZone.inside hb.toZone ⟨h,g⟩

lemma no_second (cert : Band.Clear declines broad middle bearing)
    (ha : Interior k a) (hb : Interior k b) (hab : a<b)
    (ha₀ : (moving k a slide).val=0) (hb₀ : (moving k b slide).val=0) : False := by
  apply one_crossing (f:=fun s => (moving k s slide).val) hab _ _ ha₀ hb₀
  · intro x hx
    exact ((ha.between hb hx).continuous_val slide).continuousWithinAt
  intro x hx hz
  have h := ha.between hb hx
  exact ⟨_,(h.calculation slide).1.ordinary,div_neg_of_neg_of_pos (h.down cert hz) h.pos⟩

lemma no_second_turn (cert : Band.Clear recovers broad middle bearing)
    (ha : Interior k a) (hb : Interior k b) (hab : a<b)
    (ha₀ : (moving k a rock).speed=0) (hb₀ : (moving k b rock).speed=0) : False := by
  apply one_crossing (f:=fun s => -(moving k s rock).speed) hab _ _
    (neg_eq_zero.mpr ha₀) (neg_eq_zero.mpr hb₀)
  · intro x hx
    exact ((ha.between hb hx).continuous_speed rock).neg.continuousWithinAt
  intro x hx hz
  have h := ha.between hb hx
  exact ⟨_,(h.calculation rock).2.ordinary.neg,
    neg_neg_of_pos (div_pos (h.up cert (neg_eq_zero.mp hz)) h.pos)⟩

lemma turn_between (ha : Interior k a) (hb : Interior k b) (hab : a<b)
    (ha₀ : (moving k a rock).val=0) (hb₀ : (moving k b rock).val=0) :
    ∃ u ∈ Ioo a b, (moving k u rock).speed=0 := by
  have hc : ContinuousOn (fun s => (moving k s rock).val) (Icc a b) :=
    fun _ hx => ((ha.between hb hx).continuous_val rock).continuousWithinAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero
    (f':=fun s => (moving k s rock).speed/s) hab hc (ha₀.trans hb₀.symm)
    (fun _ hx => ((ha.toZone.inside hb.toZone hx).calculation rock).1.ordinary)
  have hpos := (ha.toZone.inside hb.toZone hu).pos
  exact ⟨u,hu,(div_eq_zero_iff.mp he).resolve_right hpos.ne'⟩

lemma no_third (cert : Band.Clear recovers broad middle bearing)
    (ha : Interior k a) (hb : Interior k b) (hc : Interior k c) (hab : a<b) (hbc : b<c)
    (ha₀ : (moving k a rock).val=0) (hb₀ : (moving k b rock).val=0)
    (hc₀ : (moving k c rock).val=0) : False := by
  obtain ⟨u,h₁,hu⟩ := turn_between ha hb hab ha₀ hb₀
  obtain ⟨v,h₂,hv⟩ := turn_between hb hc hbc hb₀ hc₀
  exact no_second_turn cert (ha.toZone.inside hb.toZone h₁)
    (hb.toZone.inside hc.toZone h₂) (h₁.2.trans h₂.1) hu hv

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
