module

public import ThreeBody.EscapeSeven
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The exceptional set has zero volume in the chart -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open MeasureTheory
open scoped MeasureTheory NNReal ENNReal
variable [FiniteDimensional ℝ E] {F : E → E} {O : Set E} {Z : Parameters → E}
variable (hO : IsOpen O) (hs : ∀ x ∈ O, ContDiffAt ℝ 1 F x)
variable (hz : ContDiff ℝ 1 Z) (proj : E →L[ℝ] Coordinates)
include hO hs hz

theorem seven_null (μ : Measure Coordinates) [μ.IsAddHaarMeasure] :
    μ (bad F O Z proj) = 0 := by
  have hd : dimH (bad F O Z proj) < ((Module.finrank ℝ Coordinates : ℝ≥0) : ℝ≥0∞) := by
    rw [coords_rank]
    exact (seven_dim hO hs hz proj).trans_lt (by norm_num)
  have hv : (μH[↑(Module.finrank ℝ Coordinates)] : Measure Coordinates) (bad F O Z proj) = 0 := by
    simpa using hausdorffMeasure_of_dimH_lt hd
  exact Measure.absolutelyContinuous_isAddHaarMeasure μ _ hv

theorem seven_volume : volume (bad F O Z proj) = 0 := by
  let h₂ : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) volume
  let h₃ : (volume : Measure (ℝ × ℂ × ℂ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  let h₄ : (volume : Measure Coordinates).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℂ) volume
  exact seven_null hO hs hz proj volume

end ThreeBody.Release.Escape
