module

public import ThreeBody.SpatialWeightConditional

/-! # Continuous local densities and the isolated-contact test -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Weight
open Variation Spacing Tube Wait MeasureTheory
variable {k l b T s t δ ρ c a z h R ε C : ℝ} {φ w : ℝ → ℝ} {H : Curve φ} {E U : Set ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]
/-- An ordinary density in some neighborhood of x. The sampling
measure elsewhere need not have a density. -/
def LocalDensity (μ : Measure ℝ) (x : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousAt w x ∧ ∃ U ∈ 𝓝 x, IntegrableOn w U ∧
    ∀ E ⊆ U, MeasurableSet E → μ.real E = ∫ k in E, w k

omit [IsFiniteMeasure μ] in
theorem LocalDensity.flat {x : ℝ} (h : LocalDensity μ x w) : Flat μ x (w x) := by
  obtain ⟨hc,U,hu,hi,hm⟩ := h
  intro ε he
  have hv := Metric.continuousAt_iff.mp hc ε he
  obtain ⟨δ,hδ,hs⟩ := hv
  refine ⟨U ∩ Metric.ball x δ,inter_mem hu (Metric.ball_mem_nhds _ hδ),?_⟩
  intro E hE hme
  have hi' := hi.mono_set (hE.trans inter_subset_left)
  have hf : volume E ≠ ⊤ :=
    ne_top_of_le_ne_top (show volume (Metric.ball x δ) < ⊤ from measure_ball_lt_top).ne
      (measure_mono (hE.trans inter_subset_right))
  have hb (y : ℝ) (hy : y ∈ E) : w x - ε ≤ w y ∧ w y ≤ w x + ε := by
    have hz := hs (show dist y x < δ from (hE hy).2)
    rw [Real.dist_eq,abs_lt] at hz
    constructor <;> linarith
  have hl := setIntegral_mono_on (integrableOn_const hf) hi' hme fun y hy => (hb y hy).1
  have hr := setIntegral_mono_on hi' (integrableOn_const hf) hme fun y hy => (hb y hy).2
  rw [setIntegral_const,smul_eq_mul] at hl hr
  rw [hm _ (hE.trans inter_subset_left) hme,abs_le]
  constructor <;> linarith

omit [IsFiniteMeasure μ] in
lemma Flat.light {x : ℝ} (h : Flat μ x a) :
    Tendsto (fun r : ℝ => μ.real (Icc (x-r) (x+r))/r^((2:ℝ)/3)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨U,hu,hb⟩ := h 1 zero_lt_one
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hu
  have ht := (tendsto_nhdsWithin_iff.mp (power (by norm_num : (0:ℝ)<1/3))).1.const_mul
    (2*(a+1))
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    exact div_nonneg measureReal_nonneg (by positivity)
  filter_upwards [self_mem_nhdsWithin,hsmall.eventually (gt_mem_nhds hδ)] with r hr hrδ
  have hr' : 0 < r := hr
  have hsub : Icc (x-r) (x+r) ⊆ U := by
    rintro y ⟨hy,hy'⟩
    apply hs
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    constructor <;> linarith
  have hm := (abs_le.mp (hb _ hsub measurableSet_Icc)).2
  rw [window x hr'.le] at hm
  rw [div_le_iff₀ (by positivity),mul_assoc,←Real.rpow_add hr',
    show (1:ℝ)/3+2/3 = 1 by norm_num,Real.rpow_one]
  linarith

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
