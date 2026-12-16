module

public import ThreeBody.SpaceRarityMarker

/-! # The crossing at which the moving exception disappears -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set

variable {k a b : ℝ}

lemma lower_end : (19/2:ℝ)∈window := left_mem_Icc.mpr (by norm_num)

lemma upper_end : (21/2:ℝ)∈window := right_mem_Icc.mpr (by norm_num)

lemma marker_negative : atMarker (19/2)<0 := by
  obtain ⟨ht,hm⟩ := marker_spec lower_end
  exact (hm.1.before le_rfl ⟨ht.1.le,by linarith only [ht.2]⟩ hm.2).1

lemma marker_positive : 0<atMarker (21/2) :=
  (marker_spec upper_end).2.1.remote upper_end.1 (.inl le_rfl)

/-- The moving zero ceases to be admissible at this crossing. -/
structure Crossing (a : ℝ) : Prop where
  inside : a∈window
  at_zero : atMarker a=0

theorem crossing_exists : ∃ a, Crossing a := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc (show (19/2:ℝ)≤21/2 by norm_num)
    atMarker_cont ⟨marker_negative.le,marker_positive.le⟩
  exact ⟨a,ha,he⟩

lemma Crossing.lower (h : Crossing a) : 19/2<a :=
  lt_of_le_of_ne h.inside.1 (fun he => marker_negative.ne (he.symm ▸ h.at_zero))

lemma Crossing.upper (h : Crossing a) : a<21/2 :=
  lt_of_le_of_ne h.inside.2 (fun he => marker_positive.ne' (he ▸ h.at_zero))

lemma Crossing.before (h : Crossing a) (hk : k∈window) : atMarker k<0 ↔ k<a := by
  rw [←h.at_zero]
  exact atMarker_strict.lt_iff_lt hk h.inside

lemma Crossing.after (h : Crossing a) (hk : k∈window) : 0<atMarker k ↔ a<k := by
  rw [←h.at_zero]
  exact atMarker_strict.lt_iff_lt h.inside hk

lemma Crossing.unique (ha : Crossing a) (hb : Crossing b) : a=b :=
  atMarker_strict.injOn ha.inside hb.inside (ha.at_zero.trans hb.at_zero.symm)

lemma Crossing.no_mover (h : Crossing a) (hk : k∈window) (hle : a≤k) :
    ∀ q, ¬costs k 19 q := by
  intro q hq
  obtain ⟨⟨t,ht,hn,_⟩,_⟩ := moving_exact.mp hq
  rw [slide_unique ht (marker_spec hk).2] at hn
  exact hle.not_gt ((h.before hk).mp hn)

/-- At the crossing the larger stationary parameter is still ahead. -/
lemma Crossing.witness (h : Crossing a) : U a (33/4096)<0 :=
  (descending_U h.inside (marker_mem h.inside) (right_mem_Icc.mpr (by norm_num))
    (marker_spec h.inside).1.2).trans_eq h.at_zero

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
