module

public import ThreeBody.SpaceRarityShare

/-! # Ordering splits by the smaller mass fraction -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

/-- The smaller share of the two lighter masses. -/
def lighter (b c : ℝ) := min b c/(b+c)

/-- The split parameter for a pair. At equality its Lean value is one,
which is handled separately. -/
def parameter (b c : ℝ) := 1+b*c/(b-c)^2

namespace Arc
variable {b c a : ℝ}

lemma unequal (hb : 0<b) (hc : 0<c) (h : b≠c) : 1<parameter b c :=
  lt_add_of_pos_right _ (div_pos (mul_pos hb hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

lemma share_formula (hb : 0<b) (hc : 0<c) (h : b≠c) :
    lighter b c=toShare (parameter b c) := by
  have ht := unequal hb hc h
  have hp := add_pos hb hc
  have hq := sub_ne_zero.mpr h
  have ha : lighter b c<1/2 := by
    rw [lighter,div_lt_iff₀ hp]
    rcases lt_or_gt_of_ne h with hh|hh
    · rw [min_eq_left hh.le]
      linarith
    rw [min_eq_right hh.le]
    linarith
  have hs : (1-2*lighter b c)^2*(4*parameter b c-3)=1 := by
    rw [lighter,parameter]
    rcases le_total b c with he|he
    · rw [min_eq_left he]
      field_simp
      ring
    rw [min_eq_right he]
    field_simp
    ring
  have he := mul_right_cancel₀ (show 4*parameter b c-3≠0 by linarith only [ht])
    (hs.trans (share_square ht).symm)
  have hh := share_half ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hw|hw <;> linarith only [hw,ha,hh]

lemma split_cmp (hb : 0<b) (hc : 0<c) (h : b≠c) (ha : 1<a) :
    (lighter b c<toShare a ↔ parameter b c<a) ∧
    (lighter b c=toShare a ↔ parameter b c=a) ∧
    (toShare a<lighter b c ↔ a<parameter b c) := by
  have hmono : StrictMonoOn toShare (Set.Ioi 1) := fun _ hi _ _ he => share_strict hi he
  have hk := unequal hb hc h
  rw [share_formula hb hc h]
  exact ⟨hmono.lt_iff_lt hk ha,hmono.eq_iff_eq hk ha,hmono.lt_iff_lt ha hk⟩

lemma equal_share (hb : 0<b) : lighter b b=1/2 := by
  rw [lighter,min_self]
  field_simp
  ring

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
