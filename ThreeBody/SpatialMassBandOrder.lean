module

public import ThreeBody.SpatialMassBandWindow

/-! # Both endpoints require index eighteen and every split outside needs only sixteen -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassBand
open Rarity.Arc Rarity.Opt
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}

lemma longer (hp : 0<q) (hq : q≤cap) (hm : ratio (heaviest M)=q)
    (hn : ¬price M 16) : price M 18 := by
  rw [order_sixteen,hm,not_or,not_lt] at hn
  have hh := unequal (heaviest M).h₂ (heaviest M).h₃ hn.1
  have hz := (first hh hp).mp hn.2
  have ht := (located (lower hp hq) ⟨hh,hz⟩).1
  obtain ⟨b,j⟩ := fold_exists
  have hb : b≤21/2 := j.inside.2
  have g := none_after j (lt_trans (show b<250 by linarith only [hb]) ht)
  apply (g.diagram (M:=M) (by rw [split_eq];rfl) hh).2.1.mpr
  exact ⟨hm.symm ▸ hn.2,by simp⟩

lemma equal_pair {b c : ℝ} (hb : 0<b) (he : b=c) : lighter b c=1/2 := by
  rw [lighter,←he,min_self]
  field_simp
  ring

theorem Window.physical (g : Window q s t) (hm : ratio (heaviest M)=q) :
    (price M 16 ↔ fractionOf M<s ∨ t<fractionOf M) ∧
    (price M 18 ↔ s≤fractionOf M ∧ fractionOf M≤t) := by
  have h : ¬price M 16 ↔ s≤fractionOf M ∧ fractionOf M≤t := by
    rw [order_sixteen,hm,not_or,not_lt]
    by_cases he : (heaviest M).m₂=(heaviest M).m₃
    · have hi : t<fractionOf M := by
        rw [fractionOf,equal_pair (heaviest M).h₂ he]
        linarith only [g.range.2.2]
      exact iff_of_false (fun h => h.1 he) (fun h => hi.not_ge h.2)
    rw [and_iff_right he]
    exact (g.bracket (heaviest M).h₂ (heaviest M).h₃ he).1
  refine ⟨?_,?_⟩
  · rw [←not_iff_not,not_or,not_lt,not_lt]
    exact h
  rw [←h]
  refine ⟨?_,longer g.pos g.bound hm⟩
  intro ha hb
  have := unique_order ha hb
  omega

theorem Window.level (g : Window q s t) (hb : 0<b) (hc : 0<c) (hn : b≠c) :
    onset (parameter b c)=q ↔ lighter b c=s ∨ lighter b c=t := by
  have h := g.bracket hb hc hn
  rw [le_iff_lt_or_eq] at h
  have := g.range.2.1
  grind

end MassBand
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
