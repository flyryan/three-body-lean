module

public import ThreeBody.SpaceRarityBoundary

/-! # The exact boundary of the offset interval -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Filter
open scoped Topology
variable {s r : ℝ}

set_option maxHeartbeats 900000 in
lemma strict_good : ∃ r, 11/(qo:ℝ)<r ∧ r≤1 ∧ reach r := by
  have hw : 11/(qo:ℝ)<1 := by
    rw [div_lt_iff₀ (by linarith [ordered] : 0<(qo:ℝ))]
    linarith [ordered]
  have hf : Continuous (fun x => F x splitAt) := joint.comp (continuous_id.prodMk continuous_const)
  have hg : ∀ᶠ x in 𝓝[>] (11/(qo:ℝ)), 0<F x splitAt :=
    (hf.continuousAt.eventually (lt_mem_nhds good)).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,h⟩ :=
    ((show ∀ᶠ x in 𝓝[>] (11/(qo:ℝ)), x∈Ioo (11/(qo:ℝ)) 1 from Ioo_mem_nhdsGT hw).and hg).exists
  exact ⟨u,hu.1,hu.2.le,splitAt,by norm_num [splitAt,stop],h.le⟩

lemma too_large : ¬reach (11/(qi:ℝ)) := by
  intro h
  have hr : 19/100≤11/(qi:ℝ) := by
    rw [le_div_iff₀ (by linarith [ordered] : 0<(qi:ℝ))]
    linarith [ordered]
  have hu : 11/(qi:ℝ)≤1 := by
    rw [div_le_iff₀ (by linarith [ordered] : 0<(qi:ℝ))]
    linarith [ordered]
  obtain ⟨t,ht⟩ := h.exists_room (by linarith) hu
  have hf := no_root ht.time.le (cutoff hr ht)
  have hd := Locator.det_pos ht.time ht.early pos
  rw [F,←Locator.scale_formula _ _ _ hd.ne',ht.equation,zero_mul] at hf
  exact (lt_irrefl _ hf)

structure Break (s : ℝ) : Prop where
  top : IsGreatest {r | r∈Icc (0:ℝ) 1 ∧ reach r} s
  low : 11/(qo:ℝ)<s
  high : s<11/(qi:ℝ)

theorem exists_break : ∃ s, Break s := by
  obtain ⟨s,hs⟩ := maximum
  obtain ⟨r,hr,h₁,h₂⟩ := strict_good
  have hp : 0<11/(qo:ℝ) := div_pos (by norm_num) (by linarith [ordered])
  have hd := hr.trans_le (hs.2 (show r ∈ _ from ⟨⟨(hp.trans hr).le,h₁⟩,h₂⟩))
  refine ⟨s,hs,hd,?_⟩
  exact lt_of_not_ge (fun h => too_large (hs.1.2.down hs.1.1.2
    (div_pos (by norm_num) (by linarith [ordered])) h))

lemma Break.reserve (h : Break s) : 19/100<s := by
  apply lt_trans _ h.low
  rw [lt_div_iff₀ (by linarith [ordered] : 0<(qo:ℝ))]
  linarith [ordered]

lemma Break.bounds (h : Break s) : qi<11/s ∧ 11/s<qo := by
  have hp : 0<s := by linarith [h.reserve]
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · simpa only [mul_comm] using (lt_div_iff₀ (by linarith [ordered] : 0<(qi:ℝ))).mp h.high
  simpa only [mul_comm] using (div_lt_iff₀ (by linarith [ordered] : 0<(qo:ℝ))).mp h.low

/-- Closed at the upper offset. Beyond it even roots outside the
comparison interval cannot yield a feasible trial. -/
theorem Break.trial (h : Break s) (hr : 0<r) :
    (∃ t, Locator.Room K r t) ↔ r≤s := by
  constructor
  · rintro ⟨t,ht⟩
    by_contra! hu
    have hl : r<1 := by linarith only [pressure_bound pos ht,ht.time]
    exact hu.not_ge (h.top.2 ⟨⟨hr.le,hl.le⟩,of_room (h.reserve.trans hu).le ht⟩)
  intro h₀
  exact (h.top.1.2.down h.top.1.1.2 hr h₀).exists_room hr (h₀.trans h.top.1.1.2)

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
