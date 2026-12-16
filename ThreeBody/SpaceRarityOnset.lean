module

public import ThreeBody.SpaceRarityStable
public import ThreeBody.SpaceRarityTransition
public import ThreeBody.SpaceRaritySplitCount

/-! # A unique continuous physical threshold for every unequal split -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning Locator
open Set
variable {M : Masses} {k q b c : ℝ}

/-- The least heavy-to-pair mass ratio at which reading through
index sixteen can fail. Only used for unequal lighter masses. -/
def onset (k : ℝ) := 11/Arc.summit k

lemma onset_bound (hk : 1<k) : 11<onset k := by
  rw [onset,lt_div_iff₀ (Arc.summit_pos hk)]
  linarith only [(Arc.peak hk).limit]

theorem onset_cont (hk : 1<k) : ContinuousAt onset k :=
  continuousAt_const.div (Arc.summit_cont hk) (Arc.summit_pos hk).ne'

theorem pair_cont (hb : 0<b) (hc : 0<c) (hne : b≠c) :
    ContinuousAt (fun p : ℝ × ℝ => onset (parameter p.1 p.2)) (b,c) := by
  have ht : ContinuousAt (fun p : ℝ × ℝ => parameter p.1 p.2) (b,c) := by
    have hn := sub_ne_zero.mpr hne
    unfold parameter
    fun_prop (disch:= first | exact pow_ne_zero _ hn | simpa)
  have hu := (onset_cont (Arc.unequal hb hc hne)).tendsto.comp ht.tendsto
  exact hu

lemma short_exact (hM : curvature (heaviest M)=k) (hk : 1<k) :
    price M 16 ↔ ratio (heaviest M)<onset k := by
  obtain ⟨ha,hb⟩ := heaviest_first M
  rw [short_order,←reorder M 17,first_mass ha hb (by decide) (by decide),early_iff,hM,
    and_iff_right hk]
  change (¬Arc.feasible k (offset (heaviest M))) ↔ _
  rw [Arc.feasible_iff hk (offset_pos _),not_le,onset,ratio_eq,
    div_lt_div_iff₀ (offset_pos _) (Arc.summit_pos hk)]
  constructor <;> intro hx <;> linarith only [hx]

theorem order_sixteen (M : Masses) :
    price M 16 ↔ (heaviest M).m₂=(heaviest M).m₃ ∨
      ratio (heaviest M)<onset (parameter (heaviest M).m₂ (heaviest M).m₃) := by
  by_cases h : (heaviest M).m₂=(heaviest M).m₃
  · obtain ⟨ha,hb⟩ := heaviest_first M
    rw [short_order,←reorder M 17,first_mass ha hb (by decide) (by decide),early_iff,split_eq]
    simp [h]
  rw [or_iff_right h]
  exact short_exact (split_eq _) (Arc.unequal (heaviest M).h₂ (heaviest M).h₃ h)

/-- The physical threshold is unique even if only actual positive
masses and gravities are used to test it. -/
theorem onset_unique (hk : 1<k)
    (h : ∀ {M : Masses}, curvature (heaviest M)=k →
      (price M 16 ↔ ratio (heaviest M)<q)) : q=onset k := by
  have hl := onset_bound hk
  by_contra hh
  rcases lt_or_gt_of_ne hh with hu|hu
  · obtain ⟨x,hx,hv⟩ := exists_between (max_lt hu (show 1<onset k by linarith only [hl]))
    obtain ⟨M,hm,hr⟩ := Arc.provide hk ((le_max_right _ _).trans hx.le)
    have he := (h hm).mp ((short_exact hm hk).mpr (hr.trans_lt hv))
    exact (le_max_left _ _).trans hx.le |>.not_gt (hr.symm.trans_lt he)
  obtain ⟨M,hm,hr⟩ := Arc.provide hk (show 1≤onset k by linarith only [hl])
  exact hr.not_lt ((short_exact hm hk).mp ((h hm).mpr (hr.trans_lt hu)))

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
