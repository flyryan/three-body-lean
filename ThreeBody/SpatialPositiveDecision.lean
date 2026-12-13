module

public import ThreeBody.SpatialPositiveEscape
public import ThreeBody.SpatialPositiveEarly
public import ThreeBody.SpatialPositiveFuture
public import ThreeBody.SpatialCertifiedTime

/-! # Verified tests for the whole future and for a specified time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

def completeFuture (bits limit : ℕ) :=
  (d.parameters h).lacksSpeed d.X d.V 0 || d.testFuture h bits limit

theorem completeFuture_ok (H : d.Flight h D f)
    (ht : d.completeFuture h bits limit = true) : Ici 0 ⊆ D := by
  rw [completeFuture,Bool.or_eq_true] at ht
  rcases ht with hr|hr
  · rw [Flight,d.parameters_ok h] at H
    exact Exact.Parameters.lacksSpeed_all (d.distinct h) hr H
  exact d.testFuture_ok h H hr

theorem completeFuture_iff (H : d.Flight h D f) (he : 0 ≤ d.initialEnergy h)
    (bits : ℕ) : Ici 0 ⊆ D ↔ ∃ limit, d.completeFuture h bits limit = true := by
  refine ⟨fun ht => ?_,fun ⟨_,hl⟩ => d.completeFuture_ok h H hl⟩
  obtain ⟨n,hn⟩ := (d.testFuture_complete h H he bits).mp ht
  exact ⟨n,by simp [completeFuture,hn]⟩

/-- This test reads only the original rational input, a time and a
precision parameter. No integration or search for a path. -/
def advanced (T : ℚ) (n : ℕ) :=
  d.guaranteed h T || (d.parameters h).lacksSpeed d.X d.V T ||
    (d.parameters h).early d.X d.V T n

theorem includes (hg : d.guaranteed h T = true) (n : ℕ) : d.advanced h T n = true := by
  simp [advanced,hg]

theorem advanced_time (H : d.Flight h D f)
    (ht : d.advanced h T bits = true) : (T:ℝ) ∈ D := by
  rw [advanced,Bool.or_eq_true,Bool.or_eq_true] at ht
  rcases ht with (hg|hs)|he
  · exact d.guaranteed_time h T H hg
  · rw [Flight,d.parameters_ok h] at H
    exact Exact.Parameters.lacksSpeed_reaches (d.distinct h) hs H
  rw [Flight,d.parameters_ok h] at H
  exact Exact.Parameters.early_reaches (d.distinct h) he H

end Enclosures.Problem

end ThreeBody.Space
