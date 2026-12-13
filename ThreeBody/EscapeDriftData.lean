module

public import ThreeBody.EscapeSet
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Scalar and vector comparison data for the escaping tail -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

/-- The oscillator is measured by its squared difference F. No derivative
of its square root is required, including at a coincidence of states. -/
structure Drift (A R δ T : ℝ) (F h j : ℝ → ℝ) (v y : ℝ → ℂ) : Prop where
  nonneg : ∀ t ∈ Icc 0 T, 0 ≤ F t
  startF : √(F 0) ≤ A*δ
  starth : |h 0| ≤ A*δ
  startv : ‖v 0‖ ≤ A*δ
  starty : ‖y 0‖ ≤ A*δ
  rates : ∀ t ∈ Icc 0 T, ∃ f p q : ℝ, ∃ r z : ℂ,
    HasDerivAt F f t ∧ HasDerivAt h p t ∧ HasDerivAt j q t ∧
    HasDerivAt v r t ∧ HasDerivAt y z t ∧
    f ≤ A*√(F t)*(|h t| + √(F t)/(R+t)^3 + ‖y t‖/(R+t)^4) ∧
    |p| ≤ A*(√(F t)/(R+t)^3 + ‖y t‖/(R+t)^4) ∧
    |q| ≤ A*(√(F t)/(R+t)^3 + ‖y t‖/(R+t)^4) ∧
    ‖r‖ ≤ A*(√(F t)/(R+t)^2 + ‖y t‖/(R+t)^3) ∧
    ‖z‖ ≤ A*(√(F t) + ‖v t‖)

lemma Drift.continuous (H : Drift A R δ T F h j v y) :
    ContinuousOn F (Icc 0 T) ∧ ContinuousOn h (Icc 0 T) ∧ ContinuousOn j (Icc 0 T) ∧
    ContinuousOn v (Icc 0 T) ∧ ContinuousOn y (Icc 0 T) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> intro t ht <;>
    obtain ⟨_,_,_,_,_,ha,hb,hc,hd,he,_⟩ := H.rates t ht
  · exact ha.continuousAt.continuousWithinAt
  · exact hb.continuousAt.continuousWithinAt
  · exact hc.continuousAt.continuousWithinAt
  · exact hd.continuousAt.continuousWithinAt
  exact he.continuousAt.continuousWithinAt

end ThreeBody.Release.Escape
