module

public import ThreeBody.SpatialEndpointTime

/-! # Three outcomes before trajectory construction, at every energy -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

/-- The third answer only asserts survival past a specific time. -/
inductive Outcome where
  | complete
  | impact
  | beyond
  deriving DecidableEq, Repr

def outcome :=
  if d.staticFuture h then Outcome.complete
  else if (d.parameters h).atBound d.X d.V then Outcome.impact
  else Outcome.beyond

theorem complete_ok (H : d.Flight h D f) (hc : d.outcome h = .complete) :
    Ici 0 ⊆ D := by
  apply d.staticFuture_ok h H
  cases hg : d.staticFuture h
  · simp [outcome,hg] at hc
    split at hc <;> contradiction
  rfl

theorem impact_iff (H : d.Flight h D f) :
    d.outcome h = .impact ↔ d.staticFuture h = false ∧ d.firstDate h ∉ D := by
  cases hg : d.staticFuture h
  · rw [d.firstDate_iff h H hg]
    simp [outcome,hg]
  simp [outcome,hg]

theorem beyond_iff (H : d.Flight h D f) :
    d.outcome h = .beyond ↔ d.staticFuture h = false ∧ d.firstDate h ∈ D := by
  cases hg : d.staticFuture h
  · have ha := not_congr (d.firstDate_iff h H hg)
    rw [not_not] at ha
    simp [outcome,hg,ha]
  simp [outcome,hg]

theorem beyond_ok (H : d.Flight h D f) (hc : d.outcome h = .beyond) :
    0 < d.firstDate h ∧ ∃ u ∈ D, d.firstDate h < u := by
  obtain ⟨ht,hu⟩ := (d.beyond_iff h H).mp hc
  obtain ⟨u,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (eventually_mem_set.mpr (H.flight.isOpen.mem_nhds hu) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (d.firstDate h))))).exists
  exact ⟨d.firstDate_pos h ht,u,h₂,h₁⟩

theorem impact_domain (H : d.Flight h D f) (hc : d.outcome h = .impact) :
    D = if d.initialEnergy h < 0
      then Ioo (d.firstDate h - d.radialPeriod h) (d.firstDate h)
      else Iio (d.firstDate h) := by
  obtain ⟨ht,hu⟩ := (d.impact_iff h H).mp hc
  have ha := (d.alignment_sign h).mp ((d.firstDate_iff h H ht).mp hu)
  rw [firstDate]
  split
  · next he => exact Horizon.RadialTime.aligned_domain (d.distinct h) he H ha
  next he =>
    have hp := le_of_not_gt he
    exact interval (d.distinct h) hp (d.remaining h hp ht).1 H ha

end Enclosures.Problem

end ThreeBody.Space
