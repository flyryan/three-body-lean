module

public import ThreeBody.SpaceRarityTrend

/-! # Ordering the exceptional mass ratios -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set

variable {k t a b : ℝ}

/-- On the first part the observed mass ratio is strictly decreasing. -/
lemma Interior.reverse (ha : Interior k a) (hb : Interior k b) (hab : a<b)
    (h : b≤19/2048 ∨ k∈Icc (19/2) (21/2) ∧ b≤21/2048) :
    reading k b<reading k a := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (location k)
    (fun t => (velocity k t).w/t) hab
    (fun _ hx => (ha.between hb hx).first.dr.ordinary.continuousAt.continuousWithinAt)
    (fun _ hx => (ha.inside hb.toZone hx).first.dr.ordinary)
  have hz := (ha.inside hb.toZone hu).toZone
  have hp : 0<(velocity k u).w := by
    apply hz.offset_gain
    exact h.imp (hu.2.le.trans ·) (fun h' => ⟨h'.1,hu.2.le.trans h'.2⟩)
  have hs := div_pos hp hz.pos
  rw [he] at hs
  exact div_lt_div_of_pos_left (by norm_num) ha.pressure.1
    (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hs))

lemma Zone.normalized (h : Zone k t) :
    (278784*(4*k-3)^3)*weight k t = 25*1024^4*location k t^2 := by
  have hn := h.admissible.spread
  have he := h.balance
  unfold factor at he
  unfold weight
  field_simp
  linear_combination he

lemma Zone.compare (ha : Zone k a) (hb : Zone k b) (hw : weight k a<weight k b) :
    reading k b<reading k a := by
  have hx : 0<4*k-3 := by linarith only [ha.curve]
  have hp := mul_lt_mul_of_pos_left hw (show 0<278784*(4*k-3)^3 by positivity)
  rw [ha.normalized,hb.normalized] at hp
  have ht : location k a<location k b := by
    nlinarith only [hp,ha.pressure.1,hb.pressure.1]
  exact div_lt_div_of_pos_left (by norm_num) ha.pressure.1 ht

/-- In the small-k range the upper root may lie beyond the turning point
of the reciprocal ratio. Compare normalized squares directly there. -/
lemma span (hk : k≤19/2) (ha : zero k slide a) (hb : zero k rock b)
    (ht : a∈Icc (15/2048) (19/2048)) (hab : a<b) : reading k b<reading k a := by
  rcases le_total b (19/2048) with h|h
  · exact ha.1.reverse hb.1 hab (.inl h)
  obtain ⟨_,h₁,h₂⟩ := ha.1.before hk ht ha.2
  apply ha.1.toZone.compare hb.1.toZone
  rcases hb.1.beyond hk h hb.2 with h₃|h₃
  · exact h₁.trans h₃
  have hj := mul_lt_mul_of_pos_left hab (zero_lt_one.trans ha.1.curve)
  linarith only [h₂,h₃,hj]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
