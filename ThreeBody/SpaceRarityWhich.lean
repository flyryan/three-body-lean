module

public import ThreeBody.SpaceRarityCritical

/-! # Counting precisely on both sides and at both transitions -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

lemma precise_without {k : ℝ} {B : Finset ℝ} (hn : ∀ q, ¬costs k 19 q)
    (hb : ∀ q, q∈B ↔ costs k 20 q) : ListAt k ∅ B := by
  obtain ⟨A,C,h⟩ := catalogue k
  have he : (∅ : Finset ℝ)=A := by
    ext q
    simp only [Finset.notMem_empty,h.left,hn]
  have hf : B=C := Finset.ext fun q => (hb q).trans (h.right q).symm
  rwa [he,hf]

namespace Arc
open Set
variable {a b k : ℝ}

theorem three_at (h : Crossing a) (hk : 1<k) (hl : k<a) : ThreeAt k := by
  rcases le_total k (19/2) with hj|hj
  · exact low_three hk hj
  have hw : k∈window := ⟨hj,hl.le.trans h.inside.2⟩
  have hn := (h.before hw).mpr hl
  have hm := band_mem (marker_mem hw)
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := core_straddle hw hm hn
  have hv := (marker_spec hw).2
  have hl' := hv.1.reverse h₂.1 hy.1 (.inr ⟨hw,hy.2.le⟩)
  have hr' := h₁.1.reverse hv.1 hx.2 (.inr ⟨hw,hm.2⟩)
  exact ⟨_,_,_,hl',hr',triplet h₁ h₂ hv hx.2 hy.1 hn hl' hr'⟩

theorem two_at (h : Crossing a) (g : Fold b) (hl : a≤k) (hr : k<b) : TwoAt k := by
  have hw : k∈window := ⟨h.inside.1.trans hl,hr.le.trans g.inside.2⟩
  obtain ⟨t,ht,hn⟩ := (g.before hw).mpr hr
  obtain ⟨x,hx,y,hy,h₁,h₂⟩ := core_straddle hw ht hn
  have hxy := hx.2.trans hy.1
  refine ⟨_,_,h₁.1.reverse h₂.1 hxy (.inr ⟨hw,hy.2.le⟩),precise_without
    (h.no_mover hw hl) ?_⟩
  intro q
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact still_cost h₂
    exact still_cost h₁
  intro he
  obtain ⟨u,hu,rfl⟩ := still_ratio he
  rcases rock_options h₁ h₂ hxy hu with rfl|rfl
  · exact .inr rfl
  exact .inl rfl

theorem one_at (g : Fold b) : OneAt b := by
  obtain ⟨a,h⟩ := crossing_exists
  obtain ⟨t,ht,he⟩ := g.touches
  refine ⟨reading b t,precise_without (h.no_mover g.inside (h.first g).le) ?_⟩
  intro q
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    exact still_cost ⟨in_core g.inside ht,he⟩
  intro hh
  obtain ⟨u,hu,rfl⟩ := still_ratio hh
  rw [g.only ht he hu]

lemma Fold.nonvanishing (g : Fold b) (hk : b<k) {t : ℝ} (hz : Zone k t) :
    0<U k t := by
  have hl := g.inside.1.trans hk.le
  rcases le_total (21/2) k with hh|hh
  · exact hz.remote hl (.inl hh)
  by_contra! hn
  have hw : k∈window := ⟨hl,hh⟩
  exact hn.not_gt ((g.after hw).mpr hk t (Ioo_subset_Icc_self (zero_in_core hw hz hn)))

theorem none_after (g : Fold b) (hk : b<k) : ListAt k ∅ ∅ := by
  apply precise_without
  · intro q hq
    obtain ⟨⟨t,ht,hn,_⟩,_⟩ := moving_exact.mp hq
    exact hn.not_ge (g.nonvanishing hk ht.1.toZone).le
  intro q
  simp only [Finset.notMem_empty,false_iff]
  intro hq
  obtain ⟨t,ht,_⟩ := still_ratio hq
  exact (g.nonvanishing hk ht.1.toZone).ne' ht.2

theorem none_left (hk : k≤1) : ListAt k ∅ ∅ := by
  apply precise_without
  · intro q hq
    obtain ⟨t,ht,_⟩ := moving_ratio hq
    exact hk.not_gt ht.1.curve
  intro q
  simp only [Finset.notMem_empty,false_iff]
  intro hq
  obtain ⟨t,ht,_⟩ := still_ratio hq
  exact hk.not_gt ht.1.curve

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
