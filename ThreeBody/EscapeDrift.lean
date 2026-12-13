module

public import ThreeBody.EscapeDriftExtend

/-! # Uniform Lipschitz bound on the drift of signed angular-momentum differences -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

lemma Drift.cost_eq (A : ℝ) : cost A = 8*A^3*(1+4*A) := by
  unfold cost linear quadratic linear
  ring

theorem drift_bound (hA : 1 ≤ A) (hR : Drift.threshold A ≤ R) (hδ : 0 < δ)
    (hT : 0 ≤ T) (H : Drift A R δ T F h j v y) :
    |j T - j 0| ≤ Drift.cost A*δ/R ∧ Drift.cost A*δ/R ≤ δ/2 := by
  have D : Drift.Budget A R δ := ⟨hA,hR,hδ⟩
  have he := (D.increments H le_rfl hT le_rfl).2
  rw [add_zero] at he
  have := D.kp
  have := D.rp
  exact ⟨he.trans (sub_le_self _ (by positivity)),D.total⟩

/-- The starting height depends on the constants in the differential
bounds alone. There is no upper bound on time or hidden smallness of δ. -/
theorem small_drift (A : ℝ) (hA : 1 ≤ A) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ {R δ T : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ},
      R₀ ≤ R → 0 < δ → 0 ≤ T → Drift A R δ T F h j v y → |j T - j 0| ≤ δ/2 := by
  refine ⟨Drift.threshold A,le_max_left _ _,?_⟩
  intro R δ T F h j v y hR hδ hT H
  have hh := drift_bound hA hR hδ hT H
  exact hh.1.trans hh.2

end ThreeBody.Release.Escape
