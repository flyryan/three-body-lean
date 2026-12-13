module

public import ThreeBody.FlowSegment
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Endpoints reachable from a parameterized slice of initial states -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The flow can be partial. A point belongs only if a whole finite
segment exists and stays in O. Time zero is allowed. -/
def reached (F : E → E) (O : Set E) (Z : A → E) (proj : E →L[ℝ] B) : Set B :=
  {q | ∃ (a : A) (T : ℝ) (z : ℝ → E), 0 ≤ T ∧ z 0 = Z a ∧
    FlowPiece F (fun x => x ∈ O) T z ∧ proj (z T) = q}

/-- Points whose coordinates could come from the slice in either time direction. -/
def bad (F : E → E) (O : Set E) (Z : A → E) (proj : E →L[ℝ] B) : Set B :=
  reached F O Z proj ∪ reached (-F) O Z proj

abbrev Parameters := ℂ × ℝ × ℝ × ℝ
abbrev Coordinates := ℂ × ℝ × ℂ × ℂ

lemma params_rank : Module.finrank ℝ Parameters = 5 := by
  simp [Parameters,Module.finrank_prod,Complex.finrank_real_complex]

lemma coords_rank : Module.finrank ℝ Coordinates = 7 := by
  simp [Coordinates,Module.finrank_prod,Complex.finrank_real_complex]

end ThreeBody.Release.Escape
