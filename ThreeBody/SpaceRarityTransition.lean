module

public import ThreeBody.SpaceRarityCut
public import ThreeBody.SpaceRarityActual

/-! # Order diagram including the first transition -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning Locator

lemma short_order (M : Masses) : price M 16 ↔ Suffices M 17 := by
  refine ⟨fun h => (h 17).mpr (by decide),fun h => ?_⟩
  rcases mass_list M with j|j|j|j
  · exact j
  all_goals have := (j 17).mp h; omega

theorem Cut.Break.short_iff {s : ℝ} (h : Cut.Break s) {M : Masses}
    (hk : curvature (heaviest M)=Cut.K) :
    price M 16 ↔ ratio (heaviest M)<11/s := by
  have hs : 0<s := by linarith [h.reserve]
  obtain ⟨ha,hb⟩ := heaviest_first M
  rw [short_order,←reorder M 17,first_mass ha hb (by decide) (by decide),early_iff,hk,
    and_iff_right Cut.high,h.trial (offset_pos _),not_le,ratio_eq,div_lt_div_iff₀ (offset_pos _) hs]
  constructor <;> intro hx <;> linarith only [hx]

/-- The four distinguished ratios for lighter masses in proportion 41 to 59.
The transition to order eighteen includes its left endpoint. -/
structure Diagram (d a b c : ℝ) : Prop where
  threshold : (Cut.qi:ℝ)<d ∧ d<Cut.qo
  special : Example a b c
  short : ∀ {M : Masses}, curvature (heaviest M)=Cut.K →
    (price M 16 ↔ ratio (heaviest M)<d)

theorem diagram : ∃ d a b c, Diagram d a b c := by
  obtain ⟨s,h⟩ := Cut.exists_break
  obtain ⟨a,b,c,j⟩ := sharp
  exact ⟨11/s,a,b,c,h.bounds,j,fun hk => h.short_iff hk⟩

namespace Diagram
variable {d a b c : ℝ}
theorem order (h : Diagram d a b c) : 56<d ∧ d<a ∧ a<b ∧ b<c := by
  have hd := h.threshold
  have hh := h.special.sorted
  have hi : (56:ℝ)<Cut.qi := by norm_num [Cut.qi]
  have ho : (Cut.qo:ℝ)<57 := by norm_num [Cut.qo]
  exact ⟨hi.trans hd.1,hd.2.trans (ho.trans hh.1),hh.2⟩

theorem prices (h : Diagram d a b c) {M : Masses} (hk : curvature (heaviest M)=Cut.K) :
    (price M 16 ↔ ratio (heaviest M)<d) ∧
    (price M 18 ↔ d≤ratio (heaviest M) ∧ ratio (heaviest M)≠a ∧
      ratio (heaviest M)≠b ∧ ratio (heaviest M)≠c) ∧
    (price M 19 ↔ ratio (heaviest M)=b) ∧
    (price M 20 ↔ ratio (heaviest M)=a ∨ ratio (heaviest M)=c) := by
  obtain ⟨hb,ha,hr⟩ := h.special.all.prices (M:=M) hk
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hb ha hr
  refine ⟨h.short hk,?_,hb,ha⟩
  rw [←not_lt,←h.short hk]
  constructor
  · intro he
    have : ¬price M 16 := fun j => by have := unique_order he j; omega
    have hz := hr.mp (.inr he)
    tauto
  rintro ⟨h₀,h₁,h₂,h₃⟩
  exact (hr.mpr (by tauto)).resolve_left h₀

end Diagram

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
