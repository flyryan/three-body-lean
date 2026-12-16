module

public import ThreeBody.SpaceRarityFirstSwitch

/-! # A unique parameter with zero minimum -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set

variable {k t a b : ℝ}

/-- At the end of the stationary branch the minimum value is zero. -/
structure Fold (b : ℝ) : Prop where
  inside : b∈window
  touches : ∃ t∈core, U b t=0
  nonneg : ∀ t∈core, 0≤U b t

lemma later_zero (hk : k∈window) (ht : t∈core) (hn : U k t<0) :
    ∃ j∈window, k<j ∧ U j t=0 := by
  have hp := (in_core upper_end ht).remote upper_end.1 (.inl le_rfl)
  have hc : ContinuousOn (fun j => U j t) window :=
    moving_on rock continuousOn_id continuousOn_const (fun _ hj => (in_core hj ht).toZone)
  obtain ⟨j,hj,he⟩ := intermediate_value_Icc hk.2 (hc.mono (Icc_subset_Icc hk.1 le_rfl))
    ⟨hn.le,hp.le⟩
  exact ⟨j,⟨hk.1.trans hj.1,hj.2⟩,lt_of_le_of_ne hj.1 (by rintro rfl; exact hn.ne he),he⟩

set_option maxHeartbeats 600000 in
theorem fold_exists : ∃ b, Fold b := by
  let g : window × core → ℝ := fun z => U z.1 z.2
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    exact moving_on rock (k:=fun z : window × core => z.1)
      (t:=fun z => z.2) (by fun_prop) (by fun_prop)
      (fun z _ => (in_core z.1.2 z.2.2).toZone)
  have hc : IsCompact (g ⁻¹' ({0} : Set ℝ)) := (isClosed_singleton.preimage hg).isCompact
  have ht := band_mem (marker_mem lower_end)
  obtain ⟨j,hj,_,he⟩ := later_zero lower_end ht marker_negative
  have hn : (g ⁻¹' ({0} : Set ℝ)).Nonempty := ⟨(⟨j,hj⟩,⟨_,ht⟩),he⟩
  obtain ⟨⟨b,t⟩,hu,hb⟩ := hc.exists_isMaxOn hn
    (f:=fun z => (z.1:ℝ)) (continuous_subtype_val.comp continuous_fst).continuousOn
  refine ⟨b,b.2,⟨t,t.2,hu⟩,?_⟩
  intro s hs
  by_contra! hl
  obtain ⟨i,hi,hh,hi'⟩ := later_zero b.2 hs hl
  exact hh.not_ge (hb (a:=(⟨i,hi⟩,⟨s,hs⟩)) hi')

lemma Fold.before (h : Fold b) (hk : k∈window) :
    (∃ t∈core, U k t<0) ↔ k<b := by
  constructor
  · rintro ⟨t,ht,hn⟩
    by_contra! he
    exact hn.not_ge ((h.nonneg t ht).trans ((increasing_U ht).monotoneOn h.inside hk he))
  intro he
  obtain ⟨t,ht,hu⟩ := h.touches
  exact ⟨t,ht,(increasing_U ht hk h.inside he).trans_eq hu⟩

lemma Fold.after (h : Fold b) (hk : k∈window) :
    (∀ t∈core, 0<U k t) ↔ b<k := by
  constructor
  · intro hp
    obtain ⟨t,ht,hu⟩ := h.touches
    exact (increasing_U ht).lt_iff_lt h.inside hk |>.mp (hu.trans_lt (hp t ht))
  exact fun he t ht => (h.nonneg t ht).trans_lt (increasing_U ht h.inside hk he)

lemma Fold.upper (h : Fold b) : b<21/2 :=
  (h.after upper_end).mp (fun _ ht => (in_core upper_end ht).remote upper_end.1 (.inl le_rfl))

lemma Crossing.first (h : Crossing a) (g : Fold b) : a<b :=
  (g.before h.inside).mp ⟨_,band_mem (right_mem_Icc.mpr (by norm_num)),h.witness⟩

lemma Fold.unique (h : Fold a) (g : Fold b) : a=b := by
  rcases lt_trichotomy a b with he|he|he
  · obtain ⟨t,ht,hn⟩ := (g.before h.inside).mpr he
    exact (hn.not_ge (h.nonneg t ht)).elim
  · exact he
  obtain ⟨t,ht,hn⟩ := (h.before g.inside).mpr he
  exact (hn.not_ge (g.nonneg t ht)).elim

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
