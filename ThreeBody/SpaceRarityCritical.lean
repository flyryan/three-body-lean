module

public import ThreeBody.SpaceRarityFold

/-! # Identifying the unique stationary double root -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set Filter
open scoped Topology
variable {k t u b : ℝ}

lemma zero_in_core (hk : k∈window) (hz : Zone k t) (hu : U k t≤0) :
    t∈Ioo (7/1024) (21/2048) :=
  ⟨lt_of_not_ge (fun he => hu.not_gt (hz.remote hk.1 (.inr (.inl he)))),
   lt_of_not_ge (fun he => hu.not_gt (hz.remote hk.1 (.inr (.inr he))))⟩

lemma ends_core (hk : k∈window) : 0<U k (7/1024) ∧ 0<U k (21/2048) :=
  ⟨(in_core hk (left_mem_Icc.mpr (by norm_num))).remote hk.1 (.inr (.inl le_rfl)),
   (in_core hk (right_mem_Icc.mpr (by norm_num))).remote hk.1 (.inr (.inr le_rfl))⟩

lemma core_straddle (hk : k∈window) (ht : t∈core) (hn : U k t<0) :
    ∃ x∈Ioo (7/1024) t, ∃ y∈Ioo t (21/2048), zero k rock x ∧ zero k rock y := by
  have h₁ := in_core hk (left_mem_Icc.mpr (by norm_num))
  have h₂ := in_core hk (right_mem_Icc.mpr (by norm_num))
  exact straddle h₁.toZone h₂.toZone (zero_in_core hk (in_core hk ht).toZone hn.le)
    (ends_core hk).1 (ends_core hk).2 hn

lemma critical (hk : k∈window) (ht : t∈core)
    (hl : IsMinOn (U k) core t) (hn : U k t≤0) : (moving k t rock).speed=0 := by
  have hi := in_core hk ht
  have ho := zero_in_core hk hi.toZone hn
  have hm := hl.isLocalMin (Icc_mem_nhds ho.1 ho.2)
  have he := hm.hasDerivAt_eq_zero (hi.calculation rock).1.ordinary
  exact (div_eq_zero_iff.mp he).resolve_right hi.pos.ne'

lemma critical_unique (hk : k∈window) (ht : t∈core) (hu : u∈core)
    (h₁ : (moving k t rock).speed=0) (h₂ : (moving k u rock).speed=0) : t=u := by
  have hi := in_core hk ht
  have hj := in_core hk hu
  rcases lt_trichotomy t u with h|h|h
  · exact (no_second_turn positive hi hj h h₁ h₂).elim
  · exact h
  exact (no_second_turn positive hj hi h h₂ h₁).elim

lemma Fold.critical_at (h : Fold b) (ht : t∈core) (hu : U b t=0) :
    (moving b t rock).speed=0 :=
  critical h.inside ht (fun x hx => hu.trans_le (h.nonneg x hx)) hu.le

lemma Fold.only (h : Fold b) (ht : t∈core) (hu : U b t=0)
    (hv : zero b rock u) : t=u := by
  have hmem := Ioo_subset_Icc_self (zero_in_core h.inside hv.1.toZone hv.2.le)
  exact critical_unique h.inside ht hmem (h.critical_at ht hu) (h.critical_at hmem hv.2)

/-- One critical value is enough to verify a strict upper enclosure. -/
lemma critical_positive (hk : k∈window) (ht : t∈core)
    (he : (moving k t rock).speed=0) (hp : 0<U k t) :
    ∀ u∈core, 0<U k u := by
  intro u hu
  by_contra! hn
  have hc : ContinuousOn (U k) core :=
    moving_on rock continuousOn_const continuousOn_id fun _ hs => (in_core hk hs).toZone
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMinOn ⟨u,hu⟩ hc
  have hr := (hm hu).trans hn
  exact hp.not_ge ((critical_unique hk hs ht (critical hk hs hm hr) he) ▸ hr)

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
