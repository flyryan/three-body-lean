module

public import ThreeBody.SpaceRarityMonotone

/-! # A compact interval of attainable offsets -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set

/-- An algebraic superlevel set on a fixed interval. -/
def reach (r : ℝ) := ∃ t ∈ Icc 0 stop, 0≤F r t

lemma origin : reach 0 := ⟨0,left_mem_Icc.mpr tpos.le,by
  norm_num [F,Locator.test]⟩

lemma joint : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := by
  unfold F Locator.test Locator.det Locator.large Locator.small
  fun_prop

lemma compact : IsCompact {r | r∈Icc (0:ℝ) 1 ∧ reach r} := by
  let S := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) stop) ∩ {p : ℝ × ℝ | 0≤F p.1 p.2}
  have hc : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const joint)
  have he : {r | r∈Icc (0:ℝ) 1 ∧ reach r}=Prod.fst '' S := by
    ext r
    constructor
    · rintro ⟨hr,t,ht,he⟩
      exact ⟨(r,t),⟨⟨hr,ht⟩,he⟩,rfl⟩
    rintro ⟨⟨r,t⟩,⟨⟨hr,ht⟩,he⟩,rfl⟩
    exact ⟨hr,t,ht,he⟩
  rw [he]
  exact hc.image continuous_fst

lemma maximum : ∃ m, IsGreatest {r | r∈Icc (0:ℝ) 1 ∧ reach r} m :=
  compact.exists_isGreatest ⟨0,⟨le_rfl,zero_le_one⟩,origin⟩

variable {r s : ℝ}

lemma reach.down (hs : reach s) (hs₁ : s≤1) (hr : 0<r) (hrs : r≤s) : reach r := by
  obtain ⟨t,ht,he⟩ := hs
  have ht₀ : 0<t := ht.1.lt_of_ne
    (fun hz => (initial (hr.trans_le hrs)).not_ge (hz.symm ▸ he))
  exact ⟨t,ht,he.trans (antitone hr.le hs₁ hrs ht₀ ht.2)⟩

lemma reach.exists_room (hs : reach s) (hs₀ : 0<s) (hs₁ : s≤1) :
    ∃ t, Locator.Room K s t := by
  obtain ⟨t,ht,he⟩ := hs
  have hc : Continuous (F s) := joint.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,hu,hv⟩ :=
    intermediate_value_Icc ht.1 hc.continuousOn ⟨(initial hs₀).le,he⟩
  exact ⟨u,room hs₀ hs₁ ⟨hu.1,hu.2.trans ht.2⟩ hv⟩

lemma of_room (hr : 19/100≤r) {t : ℝ} (h : Locator.Room K r t) : reach r := by
  refine ⟨t,⟨h.time.le,(cutoff hr h).le⟩,le_of_eq ?_⟩
  rw [F,←Locator.scale_formula _ _ _ (Locator.det_pos h.time h.early pos).ne',
    h.equation,zero_mul]

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
