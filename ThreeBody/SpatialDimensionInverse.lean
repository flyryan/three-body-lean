module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # A scalar reading with nonzero derivative is a local coordinate -/
@[expose] public section
noncomputable section
open Set Filter Metric Module
open scoped Topology
namespace ThreeBody.MeasurementDimension

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {x : E} {f : E → ℝ} {L : E →L[ℝ] ℝ}

/-- One nonzero scalar derivative can serve as one local coordinate.
The other directions are unchanged to first order. -/
def straighten (L : E →L[ℝ] ℝ) (v : E) (f : E → ℝ) (y : E) :=
  y+(f y-L y) • v

omit [FiniteDimensional ℝ E] in
lemma vector (h : L≠0) : ∃ v, L v=1 := by
  obtain ⟨v,hv⟩ : ∃ v, L v≠0 := by
    by_contra! h'
    exact h (ContinuousLinearMap.ext h')
  exact ⟨(L v)⁻¹ • v,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hv]⟩

omit [FiniteDimensional ℝ E] in
lemma component {v : E} (hv : L v=1) (f : E → ℝ) (y : E) :
    L (straighten L v f y)=f y := by
  simp only [straighten,map_add,map_smul,smul_eq_mul,hv,mul_one,add_sub_cancel]

omit [FiniteDimensional ℝ E] in
lemma derivative (hd : HasFDerivAt f L x) (v : E) :
    HasFDerivAt (straighten L v f) ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) x := by
  have h₀ : HasFDerivAt (fun y => f y-L y) (0 : E →L[ℝ] ℝ) x := by
    simpa only [sub_self] using hd.fun_sub L.hasFDerivAt
  have h₁ := (hasFDerivAt_id (𝕜:=ℝ) x).fun_add (h₀.smul_const v)
  have he : (0 : E →L[ℝ] ℝ).smulRight v=0 := by ext; simp
  rw [he,add_zero] at h₁
  exact h₁

/-- A smooth inverse in a neighborhood, with a right inverse identity
throughout a possibly smaller neighborhood. -/
theorem inverse_chart (hf : ContDiffAt ℝ 1 f x) (hd : HasFDerivAt f L x) (v : E) :
    let F := straighten L v f
    ∃ g : E → E, g (F x)=x ∧ ContDiffAt ℝ 1 g (F x) ∧
      ∀ᶠ y in 𝓝 (F x), F (g y)=y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let F := straighten L v f
  have h : ContDiffAt ℝ 1 F x :=
    contDiffAt_id.add ((hf.sub L.contDiff.contDiffAt).smul contDiffAt_const)
  have he := derivative hd v
  exact ⟨h.localInverse he one_ne_zero,h.localInverse_apply_image he one_ne_zero,
    h.to_localInverse he one_ne_zero,(h.hasStrictFDerivAt he one_ne_zero).eventually_right_inverse⟩

end ThreeBody.MeasurementDimension
