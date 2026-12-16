module

public import ThreeBody.SpatialSplitSearchQuery

/-! # The true outcomes form one interval containing the optimal share, or none -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace SplitSearch
open Rarity.Arc Rarity.MassBand Rarity.MassProbe
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}
variable {L H P U A B J : ℕ}

open Transfer (part)
variable {α : ℚ} {F : ℕ → Bool}

/-- Every admissible sample lies in an interval around X exactly when it
needs order 18, with the separate possibility that all answers are negative. -/
def Profile (F : ℕ → Bool) (n : ℕ) (X : ℝ) : Prop :=
  (∀ j, 0<j → j≤n/2 → F j≠true) ∨
    ∃ s t, s≤X ∧ X≤t ∧ ∀ j, 0<j → j≤n/2 → (F j=true ↔ s≤part n j ∧ part n j≤t)

theorem profile (h : Optimal D X) (hn : 2≤n) (ha : (n:ℝ)≤α)
    (hu : (α:ℝ)/n≤MassBand.cap) : Profile (query α n) n X := by
  rcases lt_trichotomy ((α:ℝ)/n) D with h₁|h₁|h₁
  · left
    intro j hp hq he
    obtain ⟨M,hr,_,hw⟩ := at_order hn ha hp hq
    have hs := (h.cutoff _ M.G M.grav).mpr h₁ M rfl hr
    have := unique_order hs (hw.mp he)
    omega
  · refine .inr ⟨X,X,le_rfl,le_rfl,?_⟩
    intro j hp hq
    obtain ⟨M,hr,hx,hw⟩ := at_order hn ha hp hq
    rw [hw,(h.boundary M (hr.trans h₁)).2,hx]
    exact ⟨fun e => ⟨e.ge,e.le⟩,fun p => le_antisymm p.2 p.1⟩
  obtain ⟨k,g⟩ := best
  obtain ⟨rfl,rfl⟩ := h.unique g.optimal
  obtain ⟨s,t,p,hs,ht⟩ := MassBand.window g h₁ hu
  refine .inr ⟨s,t,hs.le,ht.le,?_⟩
  intro j hp hq
  obtain ⟨M,hr,hx,hw⟩ := at_order hn ha hp hq
  rw [hw,(p.physical hr).2,hx]

end SplitSearch
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
