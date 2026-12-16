module

public import ThreeBody.SpaceRarityRay

/-! # Continuous dependence of the exact transition on the mass split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Locator Set
variable {k t a b r s n : ℝ}
open Filter
open scoped Topology

lemma Domain.near_curve (h : Domain k t) (hv : 0≤surplus k t) :
    ∀ᶠ j in 𝓝 k, Domain j t := by
  have hh := h.full.maximum (h.fit.mpr hv).1
  have hd := h.denom.ne'
  have hc : ContinuousAt (fun j => pressAt j t 0) k := by
    unfold pressAt press shareAt share
    unfold den at hd ⊢
    fun_prop (disch:=assumption)
  filter_upwards [lt_mem_nhds h.curve,continuousAt_const.eventually_lt hc h.start_pos,
    (show ContinuousAt (fun j => j*t) k by fun_prop).eventually_lt continuousAt_const hh]
    with j hj hp hu
  exact ⟨⟨hj,h.pos,h.top,hu.le⟩,hp⟩

lemma stable_lower (hk : 1<k) (hr : r<summit k) :
    ∀ᶠ j in 𝓝 k, r<summit j := by
  rcases lt_or_ge r 0 with hh|hh
  · exact (lt_mem_nhds hk).mono fun _ hj => hh.trans (summit_pos hj)
  obtain ⟨s,hs,hu⟩ := exists_between hr
  obtain ⟨t,ht⟩ := (peak hk).mem
  obtain ⟨u,hj,hp,hv⟩ := interior_witness hk (hh.trans_lt hs) hu ht
  have he := hj.near_curve hv.le
  have hc : ContinuousAt (fun j => pressureAt j u) k :=
    (pressure_on (s:={j | Domain j u}) (k:=id) (t:=fun _ => u)
      continuousOn_id continuousOn_const (fun _ h => h)).continuousAt he
  have hd : ContinuousAt (fun j => surplus j u) k :=
    (surplus_on (s:={j | Domain j u}) (k:=id) (t:=fun _ => u)
      continuousOn_id continuousOn_const (fun _ h => h)).continuousAt he
  filter_upwards [he,continuousAt_const.eventually_lt hc (hs.trans_eq hp.symm),
    continuousAt_const.eventually_lt hd hv] with j ho hi hl
  exact hi.trans_le ((peak ho.curve).bound _ ⟨u,ho.room hl.le⟩)

lemma stable_upper (hk : 1<k) (hr : summit k<r) :
    ∀ᶠ j in 𝓝 k, summit j<r := by
  by_contra hn
  have hp := (summit_pos hk).trans hr
  have hv : k∈_root_.closure {j | 1<j ∧ feasible j r} := by
    rw [mem_closure_iff_frequently]
    refine ((not_eventually.mp hn).and_eventually (lt_mem_nhds hk)).mono ?_
    intro j hj
    exact ⟨hj.2,(feasible_iff hj.2 hp).mpr (not_lt.mp hj.1)⟩
  obtain ⟨K,hK,ck⟩ := mem_closure_iff_seq_limit.mp hv
  have hh := feasible_limit (R:=fun _ => r) hk hp ck tendsto_const_nhds
    (fun i => (hK i).1) (fun _ => hp) (fun i => (hK i).2)
  exact hr.not_ge ((feasible_iff hk hp).mp hh)

theorem summit_cont (hk : 1<k) : ContinuousAt summit k :=
  tendsto_order.2 ⟨fun _ h => stable_lower hk h,fun _ h => stable_upper hk h⟩

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
