module

public import ThreeBody.SpaceRarityLaunch
public import ThreeBody.SpaceRarityPatches
public import ThreeBody.SpaceRarityWitness

/-! # Exactly three irrational exceptions at a 41 to 59 split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc.Slice

lemma moving_example {t : ℝ} (h : zero (2743/324) slide t) :
    costs (2743/324) 19 (reading (2743/324) t) := by
  obtain ⟨⟨M,_,hj,hp,_⟩,_⟩ := irrational_orders 1 zero_lt_one
  have hh : heaviest M=M := by
    have hu := hj.ordering
    rw [heaviest,ite_eq_left ⟨(hu.1.trans hu.2).le,hu.2.le⟩]
  have hw : costs (2743/324) 19 (ratio M) :=
    ⟨M,by rw [hh]; exact shares hj.share,by rw [hh],hp⟩
  obtain ⟨u,hu,he⟩ := moving_ratio hw
  rwa [he,slide_unique hu h] at hw

lemma not_rational {q : ℝ} {n : ℕ} (h : costs (2743/324) n q) (hn : 18<n) :
    ∀ x : ℚ, q≠x := by
  rintro x he
  obtain ⟨M,hk,rfl,p⟩ := h
  apply hn.not_ge
  apply (p 18).mp
  rcases rational_split he hk with h₀|h₀
  · exact (h₀ _).mpr (by decide)
  exact (h₀ _).mpr le_rfl

end Arc.Slice

/-- Exhibiting one moving and two distinct still prices identifies
every possible exception, by the upper bound. -/
lemma complete {k a b c : ℝ} (ha : costs k 20 a) (hb : costs k 19 b)
    (hc : costs k 20 c) (hne : a≠c) : ListAt k {b} {a,c} := by
  obtain ⟨A,B,h⟩ := catalogue k
  have he : ({b} : Finset ℝ)=A := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr ((h.left b).mpr hb)
    simpa only [Finset.card_singleton] using h.moving
  have hf : ({a,c} : Finset ℝ)=B := by
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.insert_subset ((h.right a).mpr ha) ?_
      exact Finset.singleton_subset_iff.mpr ((h.right c).mpr hc)
    simpa [hne] using h.still
  rwa [he,hf]

/-- The complete list for 41 and 59. All three ratios are irrational.
Bounds are strict and in units of the combined lighter mass. -/
structure Example (a b c : ℝ) : Prop where
  low : 592694056/10000000<a ∧ a<592694058/10000000
  mid : 810407318/10000000<b ∧ b<810407319/10000000
  high : 954551842/10000000<c ∧ c<954551844/10000000
  real_only : ∀ x : ℚ, a≠x ∧ b≠x ∧ c≠x
  all : ListAt (2743/324) {b} {a,c}

theorem sharp : ∃ a b c : ℝ, Example a b c := by
  obtain ⟨x,hx,lx⟩ := Arc.Slice.first_root
  obtain ⟨y,hy,ly⟩ := Arc.Slice.second_root
  obtain ⟨z,hz,lz⟩ := Arc.Slice.third_root
  have ha := Arc.still_cost hx
  have hb := Arc.Slice.moving_example hy
  have hc := Arc.still_cost hz
  refine ⟨_,_,_,lx,ly,lz,fun x => ?_,complete ha hb hc (by linarith only [lx,lz])⟩
  exact ⟨Arc.Slice.not_rational ha (by decide) x,
    Arc.Slice.not_rational hb (by decide) x,Arc.Slice.not_rational hc (by decide) x⟩

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
