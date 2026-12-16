module

public import ThreeBody.SpaceRarityPhase

/-! # Interior tangency at the threshold -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Filter
open scoped Topology
variable {s t : ℝ}

lemma Break.positive (h : Break s) : 0<s := by linarith [h.reserve]

lemma Break.small (h : Break s) : s<1 := by
  apply h.high.trans
  rw [div_lt_iff₀ (by linarith [ordered] : 0<(qi:ℝ))]
  linarith [ordered]

lemma Break.maximum (h : Break s) (ht : t∈Icc 0 stop) : F s t ≤ 0 := by
  by_contra! hp
  have hf : Continuous (fun r => F r t) := joint.comp (continuous_id.prodMk continuous_const)
  have hg : ∀ᶠ r in 𝓝[>] s, 0<F r t :=
    (hf.continuousAt.eventually (lt_mem_nhds hp)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr₁⟩ :=
    ((show ∀ᶠ r in 𝓝[>] s, r∈Ioo s 1 from Ioo_mem_nhdsGT h.small).and hg).exists
  exact hr.1.not_ge (h.top.2 ⟨⟨h.positive.le.trans hr.1.le,hr.2.le⟩,t,ht,hr₁.le⟩)

theorem Break.double (h : Break s) :
    ∃ t ∈ Ioo 0 stop, F s t=0 ∧ IsLocalMax (F s) t := by
  obtain ⟨t,ht⟩ := h.top.1.2.exists_room h.positive h.small.le
  have hu : t∈Ioo 0 stop := ⟨ht.time,cutoff h.reserve.le ht⟩
  have he : F s t=0 := by
    rw [F,←Locator.scale_formula _ _ _ (Locator.det_pos ht.time ht.early pos).ne',
      ht.equation,zero_mul]
  refine ⟨t,hu,he,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hu] with w hw
  exact (h.maximum (Ioo_subset_Icc_self hw)).trans he.ge

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
