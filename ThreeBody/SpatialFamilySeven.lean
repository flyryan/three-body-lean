module

public import ThreeBody.SpatialFamilyHistory

/-! # Global closest approach and the seven visits for every allowed perturbation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Newton.Family
open Enclosures.TestFlight (problem)
variable {M : Masses} {Q V X Y : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {a r : ℝ} {ε δ : ℚ}

open Extended

variable {b : Box} {gs : List Panel} {u v w : Fin 7 → ℝ}

theorem fifthWins : Wins records ⟨4, by decide⟩ := by decide +kernel

theorem originalTotals : Expected records 3 4 := by unfold Expected; decide +kernel

theorem no_ab (hp : Surface.Profile F 0 12 records clock12 u v w) :
    ∀ t ∈ Icc (0:ℝ) 12, 3/5 < distance F .ab t := by
  have hn : ∀ i : Fin 7, (records.get i).label ≠ .ab := by decide +kernel
  intro t ht
  rcases lt_trichotomy (distance F .ab t) (3/5) with h|h|h
  · obtain ⟨i,hi,_⟩ := (hp.inside t ht .ab).mp h
    exact (hn i hi.symm).elim
  · obtain ⟨i,hi,_⟩ := (hp.equal t ht .ab).mp h
    exact (hn i hi.symm).elim
  exact h

structure Stable12 (b : Box) (M : Masses) (Q V : Triple3) (F : ℝ → Triple3) : Prop
    extends Outcome box12 b M Q V F where
  closest : ∃ a u d : Fin 7 → ℝ, Surface.Profile F 0 12 records clock12 a u d ∧
    ClosestOn F 0 12 .bc (u 4)
  totals : Totals F 12 3 4
  clear : ∀ t ∈ Icc (0:ℝ) 12, 3/5 < distance F .ab t
  counts : (Extended.Turns F 0 12).ncard = 7 ∧ (CloseVisits F 12).ncard = 7 ∧
    (Surface.contacts F 0 12).ncard = 14 ∧ (Surface.events F 0 12).ncard = 21

theorem Outcome.short (h : Outcome box12 b M Q V F) : Stable12 b M Q V F := by
  have hv := h.timeline
  change ∃ a u d : Fin 7 → ℝ, Surface.Profile F 0 ((12:ℚ):ℝ) records clock12 a u d at hv
  push_cast at hv
  obtain ⟨a,t,d,hp⟩ := hv
  have hb := boundary (by norm_num) hp
  have hc : ClosestOn F 0 12 .bc (t 4) := closestOn hp.toEpisodes hb.1 hb.2 fifthWins
  have he := hp.toEnumeration
  exact ⟨h,⟨a,t,d,hp,hc⟩,⟨fun x hx => (no_ab hp x hx).le,
    (pair_count he .ac).trans originalTotals.2.1,(pair_count he .bc).trans originalTotals.2.2⟩,
    no_ab hp,turns_card he,hp.toEpisodes.card,hp.crossing_count,hp.event_count⟩

theorem through12 (hc : checkBox box12 gs = some b)
    (h : Cube (1/2^256) M Q V) : ∃! F, Stable12 b M Q V F := by
  have h' : Cube (box12.radius:ℝ) M Q V := by
    change Cube (((1:ℚ)/2^256:ℚ):ℝ) M Q V
    push_cast
    exact h
  obtain ⟨f,hf,hu⟩ := uniform hc h'
  exact ⟨f,hf.short,fun g hg => hu g hg.toOutcome⟩

end Newton.Family

end ThreeBody.Space
