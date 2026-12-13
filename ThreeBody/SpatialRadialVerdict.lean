module

public import ThreeBody.SpatialRadialCheck

/-! # The exact endpoint test on ordinary rational inputs -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Problem
open Horizon.RadialTime
variable (d : Problem) (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3}

/-- For negative energy, true means collapse at the radial time.
False means the motion continues beyond it. -/
def boundTest : Option Bool :=
  let p := d.parameters h
  if p.energy d.X d.V = .lt then some (p.atBound d.X d.V) else none

noncomputable def boundTime :=
  instant (d.system h).physical (Search.realize d.X) (Search.realize d.V)

noncomputable def initialEnergy :=
  (d.system h).physical.energyOf (Search.realize d.X) (Search.realize d.V)

noncomputable def radialPeriod :=
  period (d.system h).physical (Search.realize d.X) (Search.realize d.V)

lemma energy_sign :
    (d.parameters h).energy d.X d.V = .lt ↔ d.initialEnergy h < 0 := by
  rw [initialEnergy,d.parameters_ok h]
  exact ((d.parameters h).ordinary_energy d.V (d.distinct h)).1

lemma alignment_sign :
    (d.parameters h).atBound d.X d.V = true ↔
    Aligned (d.system h).physical (Search.realize d.X) (Search.realize d.V) := by
  rw [d.parameters_ok h]
  exact (d.parameters h).atBound_iff d.V (d.distinct h)

theorem boundTest_spec (H : d.Flight h D f) :
    (d.boundTest h = none ↔ 0 ≤ d.initialEnergy h) ∧
    (d.boundTest h = some true ↔ d.initialEnergy h < 0 ∧ d.boundTime h ∉ D) ∧
    (d.boundTest h = some false ↔ d.initialEnergy h < 0 ∧ d.boundTime h ∈ D) := by
  have hx : Sundman.ordinary (Search.realize d.X) := d.distinct h
  simp only [boundTest,d.energy_sign h]
  by_cases he : d.initialEnergy h < 0
  · have hi := (d.alignment_sign h).trans (attained_iff hx he H).symm
    change (d.parameters h).atBound d.X d.V = true ↔ d.boundTime h ∉ D at hi
    simp only [he,ite_true,Option.some.injEq,reduceCtorEq,he.not_ge,iff_self,true_and,
      Bool.eq_false_iff,ne_eq,hi,not_not]
  simp [he,le_of_not_gt he]

theorem boundTest_domain (H : d.Flight h D f) (ht : d.boundTest h = some true) :
    D = Ioo (d.boundTime h - d.radialPeriod h) (d.boundTime h) := by
  obtain ⟨he,hn⟩ := (d.boundTest_spec h H).2.1.mp ht
  have hx : Sundman.ordinary (Search.realize d.X) := d.distinct h
  exact aligned_domain hx he H ((attained_iff hx he H).mp hn)

end Enclosures.Problem

end ThreeBody.Space
