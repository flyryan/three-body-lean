module

public import ThreeBody.SpatialTransferPrecision

/-! # The most even split at which index sixteen still fails -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Transfer
open Rarity.Arc
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}

lemma last_parameter (h : Best k) (hq : onset k≤q) :
    ∃ a, k≤a ∧ onset a≤q ∧ ∀ z, a<z → q<onset z := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_gt_atTop k).and
    (onset_unbounded.eventually (eventually_gt_atTop q)))
  have hc : ContinuousOn onset (Icc k b) :=
    fun _ ht => (onset_cont (h.curve.trans_le ht.1)).continuousWithinAt
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=q))
  have hj : (Icc k b ∩ onset ⁻¹' Iic q).Nonempty :=
    ⟨k,⟨le_rfl,(hb b le_rfl).1.le⟩,hq⟩
  have hp := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨a,ha,hm⟩ := hp.exists_isMaxOn hj continuousOn_id
  refine ⟨a,ha.1.1,ha.2,?_⟩
  intro z hz
  rcases le_total b z with hu|hu
  · exact (hb z hu).2
  by_contra! he
  exact hz.not_ge (hm (show z ∈ Icc k b ∩ onset ⁻¹' Iic q from
    ⟨⟨ha.1.1.trans hz.le,hu⟩,he⟩))

lemma last_equal (ha : 1<k) (hq : onset k≤q) (h : ∀ z, k<z → q<onset z) :
    onset k=q := by
  refine hq.eq_or_lt.resolve_right ?_
  intro hu
  have hx : ∀ᶠ z in 𝓝[>] k, k<z := self_mem_nhdsWithin
  have hy : ∀ᶠ z in 𝓝[>] k, onset z<q :=
    ((onset_cont ha).continuousWithinAt (s:=Ioi k)).eventually (gt_mem_nhds hu)
  obtain ⟨z,hz,hv⟩ := (hx.and hy).exists
  exact (h z hz).not_ge (le_of_lt hv)

theorem last (h : Best k) (hq : onset k≤q) :
    ∃ s, Room s ∧ edge s=q ∧ ∀ t, s<t → t<1/2 → q<edge t := by
  obtain ⟨a,ha,hb,hc⟩ := last_parameter h hq
  have hj := h.high.trans_le ha
  refine ⟨toShare a,inside hj,?_,?_⟩
  · rw [edge,back hj]
    exact last_equal (h.curve.trans_le ha) hb hc
  intro t ht hu
  have hr : Room t := ⟨(inside hj).1.trans ht,hu⟩
  apply hc
  have hs := share_formula hr.pos hr.other hr.ordered.ne
  rw [lighter,min_eq_left hr.ordered.le,add_sub_cancel,div_one] at hs
  by_contra! he
  rcases lt_or_eq_of_le he with he|he
  · exact ht.not_ge (hs.trans_lt (share_strict (unequal hr.pos hr.other hr.ordered.ne) he)).le
  exact ht.ne (hs.trans (congrArg toShare he)).symm

end Transfer
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
