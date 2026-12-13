module

public import ThreeBody.SpatialPositiveObservation
public import ThreeBody.SpatialInputProgram

/-! # A complete semidecision for a nonnegative-energy future -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.PositiveTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}
  {T ε : ℚ} {bits limit : ℕ}

def horizon (bits : ℕ) := (d.parameters h).observation d.X bits

theorem horizon_iff (H : d.Flight h D f) (he : 0 ≤ d.initialEnergy h) (bits : ℕ) :
    (d.horizon h bits:ℝ) ∈ D ↔ Ici 0 ⊆ D := by
  rw [Flight,d.parameters_ok h] at H
  rw [initialEnergy,d.parameters_ok h] at he
  exact (d.parameters h).observation_iff (d.distinct h) he H bits

/-- If the energy is nonnegative then the solver stabilizes at this
one rational time precisely for the inputs with a complete future. -/
theorem future_iff (H : d.Flight h D f) (he : 0 ≤ d.initialEnergy h)
    (bits : ℕ) (hε : 0 < ε) :
    Ici 0 ⊆ D ↔ ∃ y, ∀ᶠ limit in atTop, d.run (d.horizon h bits) ε limit = some y :=
  (d.horizon_iff h H he bits).symm.trans (eventually_iff h H _ hε)

/-- A single passing level certifies the whole future. Failure of a
particular level is inconclusive. -/
theorem future_of_run (H : d.Flight h D f) (he : 0 ≤ d.initialEnergy h)
    {y : Result} (hy : d.run (d.horizon h bits) ε limit = some y) : Ici 0 ⊆ D :=
  (d.horizon_iff h H he bits).mp (run_ok h H hy).2.1

/-- A test with a finite search limit. A nonzero angular momentum
already suffices. For negative energy and zero angular momentum
this particular test gives no conclusion. -/
def testFuture (bits limit : ℕ) :=
  if d.spin h then true
  else if (d.parameters h).energy d.X d.V = .lt then false
  else (d.run (d.horizon h bits) 1 limit).isSome

theorem testFuture_ok (H : d.Flight h D f)
    (ht : d.testFuture h bits limit = true) : Ici 0 ⊆ D := by
  rw [testFuture] at ht
  split at ht
  · next hs =>
      obtain ⟨x,y,hxy⟩ := d.spin_ok h hs
      rw [fromTrio_ok,fromTrio_ok] at hxy
      rw [H.all x y hxy]
      exact subset_univ _
  split at ht
  · contradiction
  next hn =>
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp ht
    exact d.future_of_run h H (not_lt.mp (mt (d.energy_sign h).mpr hn)) hy

theorem testFuture_complete (H : d.Flight h D f)
    (he : 0 ≤ d.initialEnergy h) (bits : ℕ) :
    Ici 0 ⊆ D ↔ ∃ limit, d.testFuture h bits limit = true := by
  refine ⟨fun hf => ?_, fun ⟨_,hl⟩ => d.testFuture_ok h H hl⟩
  obtain ⟨_,hy⟩ := (d.future_iff h H he bits (by norm_num : (0:ℚ)<1)).mp hf
  obtain ⟨l,hl⟩ := hy.exists
  have hn := mt (d.energy_sign h).mp he.not_gt
  exact ⟨l,by simp [testFuture,hn,hl]⟩

end Enclosures.Problem

end ThreeBody.Space
