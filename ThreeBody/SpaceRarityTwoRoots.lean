module

public import ThreeBody.SpaceRarityOrder

/-! # Counting at an interior probe -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc
open Set

variable {k a b t v : ℝ}

lemma along_on (e : Expr) (ha : Zone k a) (hb : Zone k b) :
    ContinuousOn (fun t => (moving k t e).val) (Icc a b) :=
  moving_on e continuousOn_const continuousOn_id (fun _ hx => ha.intermediate hb hx)

lemma falls_through (e : Expr) (ha : Zone k a) (hb : Zone k b) (hab : a<b)
    (hl : 0<(moving k a e).val) (hr : (moving k b e).val<0) :
    ∃ t∈Ioo a b, zero k e t := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab.le (along_on e ha hb) ⟨hr.le,hl.le⟩
  have ho : t∈Ioo a b :=
    ⟨lt_of_le_of_ne ht.1 (by rintro rfl; exact hl.ne' he),
      lt_of_le_of_ne ht.2 (by rintro rfl; exact hr.ne he)⟩
  exact ⟨t,ho,ha.inside hb ho,he⟩

/-- Negative at an interior probe forces two distinct stationary roots.
The contract includes their positions relative to the probe. -/
theorem straddle (ha : Zone k a) (hb : Zone k b) (ht : t∈Ioo a b)
    (hl : 0<U k a) (hr : 0<U k b) (hn : U k t<0) :
    ∃ l∈Ioo a t, ∃ r∈Ioo t b, zero k rock l ∧ zero k rock r := by
  have hz := ha.intermediate hb (Ioo_subset_Icc_self ht)
  obtain ⟨l,hl',hl₀⟩ := falls_through rock ha hz ht.1 hl hn
  obtain ⟨r,hr',hr₀⟩ := intermediate_value_Icc ht.2.le (along_on rock hz hb) ⟨hn.le,hr.le⟩
  have ho : r∈Ioo t b :=
    ⟨lt_of_le_of_ne hr'.1 (by rintro rfl; exact hn.ne hr₀),
      lt_of_le_of_ne hr'.2 (by rintro rfl; exact hr.ne' hr₀)⟩
  exact ⟨l,hl',r,ho,hl₀,hz.inside hb ho,hr₀⟩

lemma rock_options (ha : zero k rock a) (hb : zero k rock b) (hab : a<b)
    (ht : zero k rock t) : t=a ∨ t=b := by
  have hn : ∀ {x y z : ℝ}, zero k rock x → zero k rock y → zero k rock z →
      x<y → y<z → False :=
    fun hx hy hz hxy hyz => no_third positive hx.1 hy.1 hz.1 hxy hyz hx.2 hy.2 hz.2
  rcases lt_trichotomy t a with h|h|h
  · exact (hn ht ha hb h hab).elim
  · exact .inl h
  rcases lt_trichotomy t b with g|g|g
  · exact (hn ha ht hb h g).elim
  · exact .inr g
  exact (hn ha hb ht hab g).elim

/-- The three roots are encountered in the opposite order in mass space. -/
theorem triplet (ha : zero k rock a) (hb : zero k rock b) (hv : zero k slide v)
    (hav : a<v) (hvb : v<b) (hn : U k v<0)
    (hl : reading k b<reading k v) (hr : reading k v<reading k a) :
    ListAt k {reading k v} {reading k b,reading k a} := by
  refine complete (still_cost hb) (moving_exact.mpr ⟨⟨v,hv,hn,rfl⟩,?_⟩)
    (still_cost ha) (hl.trans hr).ne
  intro he
  obtain ⟨t,ht,ht'⟩ := still_ratio he
  rcases rock_options ha hb (hav.trans hvb) ht with rfl|rfl
  · exact hr.ne ht'
  exact hl.ne' ht'

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
