module

public import ThreeBody.SpatialEndpointQuery

/-! # Combining a conclusive impact test with a complete search for infinite futures -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

open Arithmetic

/-- Try the exact test first. The optional bounded search can promote a
"beyond" result to a certificate for the whole future. -/
def assess (bits limit : ℕ) : Outcome :=
  if d.outcome h = .beyond && d.completeFuture h bits limit then .complete else d.outcome h

theorem assess_complete (H : d.Flight h D f)
    (hc : d.assess h bits limit = .complete) : Ici 0 ⊆ D := by
  unfold assess at hc
  split at hc
  · next hh => exact d.completeFuture_ok h H (Bool.and_eq_true_iff.mp hh).2
  exact d.complete_ok h H hc

theorem assess_impact :
    d.assess h bits limit = .impact ↔ d.outcome h = .impact := by
  unfold assess
  split
  · next hh =>
    have ha := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
    simp [ha]
  exact Iff.rfl

theorem assess_beyond (H : d.Flight h D f)
    (hc : d.assess h bits limit = .beyond) :
    0 < d.firstDate h ∧ ∃ u ∈ D, d.firstDate h < u := by
  unfold assess at hc
  split at hc
  · contradiction
  exact d.beyond_ok h H hc

theorem identifies_complete (H : d.Flight h D f) (he : 0 ≤ d.initialEnergy h)
    (bits : ℕ) :
    Ici 0 ⊆ D ↔ ∃ limit, d.assess h bits limit = .complete := by
  refine ⟨fun hh => ?_,fun ⟨_,ht⟩ => d.assess_complete h H ht⟩
  obtain ⟨l,hl⟩ := (d.completeFuture_iff h H he bits).mp hh
  have hn : d.outcome h ≠ .impact := by
    intro hi
    obtain ⟨ht,hg⟩ := (d.impact_iff h H).mp hi
    exact hg (hh (d.firstDate_pos h ht).le)
  refine ⟨l,?_⟩
  cases hx : d.outcome h <;> simp [assess,hx,hl] at *

end Enclosures.Problem

end ThreeBody.Space
