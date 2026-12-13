module

public import ThreeBody.EscapeDimension

/-! # A five-dimensional source misses a dense set of seven coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

open MeasureTheory
variable [FiniteDimensional ℝ E] {F : E → E} {O : Set E} {Z : Parameters → E}
variable (hO : IsOpen O) (hs : ∀ x ∈ O, ContDiffAt ℝ 1 F x)
variable (hz : ContDiff ℝ 1 Z) (proj : E →L[ℝ] Coordinates)
include hO hs hz

/-- Five parameters and the choice of time give at most six dimensions
of endpoints, including the union of the forward and reverse families. -/
theorem seven_dim : dimH (bad F O Z proj) ≤ 6 := by
  have hh := bad_dim hO hs (hz.differentiable one_ne_zero) proj
  rw [params_rank] at hh
  norm_num at hh
  exact hh

theorem seven : Dense (bad F O Z proj)ᶜ := by
  apply avoid hO hs (hz.differentiable one_ne_zero)
  rw [params_rank,coords_rank]
  decide

end ThreeBody.Release.Escape
