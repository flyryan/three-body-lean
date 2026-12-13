module

public import ThreeBody.SpatialEndpointInputs

/-! # The same energy, size and rate give the same time but different outcomes -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Twins
open Horizon.RadialTime

noncomputable def target : ℝ := √2 / √(2145/311) * (π/2)

theorem shared_values {d : Problem} {h : d.Valid} (hx : SameData d h) :
    (d.system h).physical.spread (Search.realize d.X) = 2 ∧
    (d.system h).physical.relative (Search.realize d.X) (Search.realize d.V) = 0 ∧
    d.initialEnergy h = -2145/622 ∧ d.boundTime h = target := by
  obtain ⟨ha,hb,hc⟩ := hx
  have he := ((d.parameters h).ordinary_compare d.V (2145/311) 0 (d.distinct h)).2.1.mp hc
  norm_num at he
  rw [Problem.initialEnergy,Problem.boundTime,instant,d.parameters_ok h]
  change (d.parameters h).real.spread (Exact.embed d.X) = 2 ∧
    (d.parameters h).real.relative (Exact.embed d.X) (Exact.embed d.V) = 0 ∧
    (d.parameters h).real.energyOf (Exact.embed d.X) (Exact.embed d.V) = -2145/622 ∧
    duration (√(-2 * (d.parameters h).real.energyOf (Exact.embed d.X) (Exact.embed d.V)))
      ((d.parameters h).real.spread (Exact.embed d.X))
      ((d.parameters h).real.relative (Exact.embed d.X) (Exact.embed d.V)) = _
  have hg : (d.parameters h).real.energyOf (Exact.embed d.X) (Exact.embed d.V) =
      -2145/622 := by linarith only [he]
  rw [← Exact.Parameters.size_cast,← Exact.Parameters.relative_cast,ha,hb,hg]
  norm_num [duration_rest,target]

theorem zero_spin : first.spin validA = false ∧ second.spin validB = false := by
  decide +kernel

theorem different_futures {A B : Set ℝ} {f g : ℝ → Triple3}
    (hf : first.Flight validA A f) (hg : second.Flight validB B g) :
    A = Ioo (target - first.radialPeriod validA) target ∧ target ∉ A ∧ target ∈ B := by
  have ha := (shared_values sameA.1).2.2.2
  have hb := (shared_values sameB.1).2.2.2
  have hA := first.boundTest_domain validA hf sameA.2
  have hB := ((second.boundTest_spec validB hg).2.2.mp sameB.2).2
  rw [ha] at hA
  rw [hb] at hB
  exact ⟨hA,by rw [hA]; exact fun h => lt_irrefl target h.2,hB⟩

end Enclosures.Twins

end ThreeBody.Space
