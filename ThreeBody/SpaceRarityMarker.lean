module

public import ThreeBody.SpaceRarityBoxDomain

/-! # Continuity and motion of the unique crossing -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set
variable {k t : ℝ}

lemma meeting (hk : k∈window) :
    ∃ t∈Ioo (15/2048) (33/4096), zero k slide t := by
  have ha := (in_core hk (band_mem (left_mem_Icc.mpr (by norm_num)))).toZone
  have hb := (in_core hk (band_mem (right_mem_Icc.mpr (by norm_num)))).toZone
  exact falls_through slide ha hb (by norm_num) (ha.starts hk.2 rfl) (hb.soon hk.1 hk.2 rfl)

open Classical in
def marker (k : ℝ) := if h : k∈window then (meeting h).choose else 0

lemma marker_spec (hk : k∈window) :
    marker k∈Ioo (15/2048) (33/4096) ∧ zero k slide (marker k) := by
  rw [marker,dite_eq_left hk]
  exact (meeting hk).choose_spec

lemma marker_mem (hk : k∈window) : marker k∈localBand :=
  Ioo_subset_Icc_self (marker_spec hk).1

lemma marker_root (hk : k∈window) : V k (marker k)=0 := (marker_spec hk).2.2

/-- The graph is a closed subset of the compact rectangle. -/
lemma marker_cont : ContinuousOn marker window := by
  let f : window → localBand := fun k => ⟨marker k,marker_mem k.2⟩
  let g : window × localBand → ℝ := fun z => V z.1 z.2
  have hg : Continuous g := by
    apply continuousOn_univ.mp
    exact moving_on slide (k:=fun z : window × localBand => z.1)
      (t:=fun z => z.2) (by fun_prop) (by fun_prop)
      (fun z _ => (in_core z.1.2 (band_mem z.2.2)).toZone)
  have he : Function.graph f = g ⁻¹' ({0} : Set ℝ) := by
    ext ⟨k,t⟩
    change f k=t ↔ V k t=0
    constructor
    · rintro rfl
      exact marker_root k.2
    intro hv
    apply Subtype.ext
    exact slide_unique (marker_spec k.2).2 ⟨in_core k.2 (band_mem t.2),hv⟩
  have hf : Continuous f := continuous_of_isClosed_graph (by
    rw [he]; exact isClosed_singleton.preimage hg)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hf)

lemma marker_anti : StrictAntiOn marker window := by
  intro k hk j hj hkj
  have he : 0<V k (marker j) := by
    rw [←marker_root hj]
    exact decreasing_V (marker_mem hj) hk hj hkj
  have ha := (in_core hk (band_mem (marker_mem hj))).toZone
  have hb := (in_core hk (band_mem (right_mem_Icc.mpr (by norm_num)))).toZone
  obtain ⟨v,hv,hv'⟩ := falls_through slide ha hb (marker_spec hj).1.2
    he (hb.soon hk.1 hk.2 rfl)
  rw [slide_unique (marker_spec hk).2 hv']
  exact hv.1

def atMarker (k : ℝ) := U k (marker k)

lemma atMarker_cont : ContinuousOn atMarker window :=
  moving_on rock continuousOn_id marker_cont fun _ hk =>
    (in_core hk (band_mem (marker_mem hk))).toZone

lemma atMarker_strict : StrictMonoOn atMarker window := by
  intro k hk j hj hkj
  exact (increasing_U (band_mem (marker_mem hk)) hk hj hkj).trans
    (descending_U hj (marker_mem hj) (marker_mem hk) (marker_anti hk hj hkj))

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
