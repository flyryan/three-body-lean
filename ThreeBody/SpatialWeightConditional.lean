module

public import ThreeBody.SpatialWeightCriterion

/-! # Uniform conditional agreement for all measurable subevents -/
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
variable {A : ℝ → Set ℝ}

/-- Conditional probabilities, with the same denominator event for
both laws. The denominator is strictly positive for all small R. -/
def conditional (μ : Measure ℝ) (φ : ℝ → ℝ) (E : Set ℝ) (R : ℝ) :=
  μ.real E / μ.real (close φ R)

omit [IsFiniteMeasure μ] in
lemma Rate.positive (hr : Rate H c μ a) (g : Laws H c) (ha : 0 < a) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < μ.real (close φ R) := by
  filter_upwards [hr.eventually (lt_mem_nhds (mul_pos ha (constant_pos g))),
    self_mem_nhdsWithin] with R h hp
  have hr' : 0 < R := hp
  rwa [lt_div_iff₀ (show 0 < R^((1:ℝ)/3) by positivity),zero_mul] at h

omit [IsFiniteMeasure μ] in
lemma Agreement.relative (hu : Agreement φ μ a) (g : Laws H c) (ha : 0 < a)
    (hA : Event φ A) :
    Tendsto (fun R => (μ.real (A R)-a*volume.real (A R))/μ.real (close φ R))
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (hu A hA).div (hu.rate g) (mul_pos ha (constant_pos g)).ne'
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hr
  have hr' : 0 < R := hr
  rw [Pi.div_apply,div_div_div_cancel_right₀ (show R^((1:ℝ)/3) ≠ 0 by positivity)]

lemma damp {u v : ℝ → ℝ} (ht : Tendsto v (𝓝[>] 0) (𝓝 0))
    (hb : ∀ᶠ R : ℝ in 𝓝[>] 0, u R ∈ Icc (0:ℝ) 1) :
    Tendsto (fun R => u R*v R) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hb,Metric.tendsto_nhds.mp ht ε he] with R hu hv
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hu.1]
  rw [Real.dist_eq,sub_zero] at hv
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hu.2) hv

omit [IsFiniteMeasure μ] in
theorem Agreement.conditional (hu : Agreement φ μ a) (g : Laws H c) (ha : 0 < a)
    (hA : Event φ A) :
    Tendsto (fun R => Weight.conditional μ φ (A R) R - Weight.conditional volume φ (A R) R)
      (𝓝[>] 0) (𝓝 0) := by
  have hb : ∀ᶠ R : ℝ in 𝓝[>] 0, Weight.conditional volume φ (A R) R ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hA] with R h
    exact ⟨div_nonneg measureReal_nonneg measureReal_nonneg,
      div_le_one_of_le₀ (measureReal_mono h.2 (close_finite φ R)) measureReal_nonneg⟩
  have ht := (hu.relative g ha hA).sub (damp (hu.relative g ha (total H)) hb)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(hu.rate g).positive g ha,self_mem_nhdsWithin] with R hp hr
  have hv := visits H R hr
  rw [same_length] at hv
  unfold Weight.conditional
  field_simp
  ring

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
