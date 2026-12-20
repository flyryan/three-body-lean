module

public import ParabolicEscape.Remainder
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {a d s t : ℝ}

/-- One lost Taylor coefficient gives enough decay for the singular integral. -/
theorem cancels (p : ContDiffAt ℝ 2 f 0) (h : HasDerivAt f 0 0) :
    Tendsto (fun s:ℝ => (s^3)⁻¹ • (f (s^2) - f 0)) (𝓝[>] 0) (𝓝 0) := by
  have b : ContDiffAt ℝ 1 (deriv f) 0 := p.derivWithin (by norm_num)
  obtain ⟨K,U,v,k⟩ := b.exists_lipschitzOnWith
  have g : ∀ᶠ x in 𝓝 (0:ℝ), x∈U ∧ DifferentiableAt ℝ f x := by
    filter_upwards [v,p.eventually (by norm_num)] with x i j
    exact ⟨i,j.differentiableAt (by norm_num)⟩
  obtain ⟨r,l,z⟩ := Metric.eventually_nhds_iff.mp g
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have id0 : Tendsto (fun s:ℝ=>s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have e : Tendsto (fun s:ℝ=> (K:ℝ)*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(K:ℝ))).mul id0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (.of_forall fun _=>norm_nonneg _) ?_
  have w : Tendsto (fun s:ℝ=>s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using id0.pow 2
  filter_upwards [self_mem_nhdsWithin,w.eventually (gt_mem_nhds l)] with s ps q
  change 0<s at ps
  change s^2<r at q
  have u (x:ℝ) (i:x∈Icc 0 (s^2)) : x∈U ∧ DifferentiableAt ℝ f x :=
    z (by rw [Real.dist_eq,sub_zero,abs_of_nonneg i.1];exact i.2.trans_lt q)
  have right : s^2∈Icc 0 (s^2) := ⟨sq_nonneg _, le_rfl⟩
  have a := norm_image_sub_le_of_norm_deriv_le_segment' (f':=deriv f) (C:=(K:ℝ)*s^2)
    (fun x i=>(u x i).2.hasDerivAt.hasDerivWithinAt)
    (fun x i=>by
      have y:=k.dist_le_mul x (u x (Ico_subset_Icc_self i)).1 0 (mem_of_mem_nhds v)
      rw [h.deriv,dist_zero_right,Real.dist_eq,sub_zero,abs_of_nonneg i.1] at y
      exact y.trans (mul_le_mul_of_nonneg_left i.2.le K.coe_nonneg)) _ right
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<(s^3)⁻¹)]
  apply le_trans (mul_le_mul_of_nonneg_left a (by positivity))
  exact le_of_eq (by field_simp;ring)

end ParabolicEscape
