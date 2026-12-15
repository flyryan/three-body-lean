module

public import ThreeBody.WaveFiveMeasurable
public import ThreeBody.WaveFiveControls

/-! # A finite probability guarantee through the closest pass, even with input errors -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Reduce.Five
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
variable {p q k l r t : ℝ} {n : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
open Slow.Tube
variable {u v : ℝ → ℝ}

/-- The same interval bounds hold for every permitted measurable way
of perturbing both velocities, starting with a uniform nominal input. -/
theorem probability (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10)
    (he : Allowed p u v) (h₁ : Measurable u) (h₂ : Measurable v) :
    MeasurableSet (success u v) ∧
    7106/10^7 ≤ volume.real (success u v) / volume.real rightInterval ∧
    volume.real (success u v) / volume.real rightInterval < 1/1000 := by
  obtain ⟨_,_,h⟩ := robust_sets hp hu
  exact ⟨success_measurable he h₁ h₂,h.range he⟩

/-- With exact velocities, deleting every collision setting or launch
with zero infimum leaves the probability unchanged. This deletion does
not apply to a rounding rule that may concentrate mass on one point. -/
theorem exact_draw (hp : 1 ≤ p) (hu : p ≤ 1+3/10^10) :
    let S := success (fun _ => p) id
    let A := S \ (Curve.constant hp).spectrum
    MeasurableSet A ∧ volume.real A = volume.real S ∧
    7106/10^7 ≤ volume.real A / volume.real rightInterval ∧
    volume.real A / volume.real rightInterval < 1/1000 := by
  have he : Allowed p (fun _ => p) id :=
    fun _ _ => ⟨hp,hu,by norm_num,by norm_num⟩
  obtain ⟨hm,h₁,h₂⟩ := probability hp hu he measurable_const measurable_id
  have hh : volume.real (success (fun _ => p) id \ (Curve.constant hp).spectrum) =
      volume.real (success (fun _ => p) id) := by
    unfold Measure.real
    rw [measure_sdiff_null (negligible (Curve.constant hp))]
  refine ⟨hm.diff (Tube.countable _).measurableSet,hh,?_⟩
  rw [hh]
  exact ⟨h₁,h₂⟩

end Tidal.Shooting.Reduce.Five

end ThreeBody.Space
