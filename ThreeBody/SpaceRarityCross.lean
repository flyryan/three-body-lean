module

public import ThreeBody.SpaceRaritySigns

/-! # A one-directional crossing test -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology

variable {f : ℝ → ℝ} {a b : ℝ}

/-- At every zero the graph crosses strictly downwards. Two zeros would
force a first return to zero with the wrong direction. -/
theorem one_crossing (hab : a<b) (hc : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Icc a b, f x=0 → ∃ y, HasDerivAt f y x ∧ y<0)
    (ha : f a=0) (hb : f b=0) : False := by
  obtain ⟨y,hy,hy₀⟩ := hf a (left_mem_Icc.mpr hab.le) ha
  have hl : ∀ᶠ x in 𝓝[>] a, _root_.slope f a x<0 :=
    (hy.tendsto_slope.eventually (gt_mem_nhds hy₀)).filter_mono (nhdsGT_le_nhdsNE a)
  obtain ⟨x,hx,hs⟩ :=
    ((show ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b from Ioo_mem_nhdsGT hab).and hl).exists
  have hn : f x<0 := by
    rw [slope_def_field,ha,sub_zero] at hs
    simpa only [zero_mul] using (div_lt_iff₀ (sub_pos.mpr hx.1)).mp hs
  have hI : Icc x b ⊆ Icc a b := Icc_subset_Icc hx.1.le le_rfl
  have hK : IsCompact (Icc x b ∩ f ⁻¹' ({0} : Set ℝ)) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono hI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  obtain ⟨z,hz⟩ := hK.exists_isLeast ⟨b,right_mem_Icc.mpr hx.2.le,hb⟩
  have hz₀ : f z=0 := hz.1.2
  have hxz : x<z := lt_of_le_of_ne hz.1.1.1 (fun h => hn.ne (h.symm ▸ hz₀))
  obtain ⟨w,hw,hw₀⟩ := hf z (hI hz.1.1) hz₀
  have hr : ∀ᶠ u in 𝓝[<] z, _root_.slope f z u<0 :=
    (hw.tendsto_slope.eventually (gt_mem_nhds hw₀)).filter_mono (nhdsLT_le_nhdsNE z)
  obtain ⟨u,hu,hsu⟩ :=
    ((show ∀ᶠ u in 𝓝[<] z, u ∈ Ioo x z from Ioo_mem_nhdsLT hxz).and hr).exists
  have hp : 0<f u := by
    rw [slope_def_field,hz₀,sub_zero] at hsu
    simpa only [zero_mul] using (div_lt_iff_of_neg (sub_neg.mpr hu.2)).mp hsu
  have hi : Icc x u ⊆ Icc x b := Icc_subset_Icc le_rfl (hu.2.le.trans hz.1.1.2)
  obtain ⟨q,hq,hq₀⟩ :=
    intermediate_value_Icc hu.1.le (hc.mono (hi.trans hI)) ⟨hn.le,hp.le⟩
  exact (hq.2.trans_lt hu.2).not_ge (hz.2 ⟨hi hq,hq₀⟩)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
