module

public import ThreeBody.SpatialWeightFailure

/-! # Uniformity over every measurable selection of successful launches -/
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
/-- Quantification over all measurable subsets is inside the limit.
Equivalently, the conditional laws converge in total variation. -/
def UniformAgreement (φ : ℝ → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ R : ℝ in 𝓝[>] 0,
    ∀ E ⊆ close φ R, MeasurableSet E →
      |conditional μ φ E R - conditional volume φ E R| < ε

omit [IsFiniteMeasure μ] in
theorem Agreement.uniform (hu : Agreement φ μ a) (g : Laws H c) (ha : 0 < a) :
    UniformAgreement φ μ := by
  classical
  intro ε he
  let bad (R : ℝ) (E : Set ℝ) := E ⊆ close φ R ∧ MeasurableSet E ∧
    ¬|Weight.conditional μ φ E R - Weight.conditional volume φ E R| < ε
  let A (R : ℝ) := if h : ∃ E, bad R E then h.choose else ∅
  have he' (R : ℝ) (h : ∃ E, bad R E) : bad R (A R) := by
    rw [show A R = h.choose from dite_eq_left h]
    exact h.choose_spec
  have hA : Event φ A := by
    apply Eventually.of_forall
    intro R
    by_cases h : ∃ E, bad R E
    · exact ⟨(he' R h).2.1,(he' R h).1⟩
    rw [show A R = ∅ from dite_eq_right h]
    exact ⟨MeasurableSet.empty,empty_subset _⟩
  filter_upwards [Metric.tendsto_nhds.mp (hu.conditional g ha hA) ε he] with R hr
  intro E h₁ h₂
  by_contra h
  rw [Real.dist_eq,sub_zero] at hr
  exact (he' R ⟨E,h₁,h₂,h⟩).2.2 hr

/-- The conditional agreement itself forces the isolated-contact test
once a positive local density is given at the limiting velocity. -/
theorem uniform_iff {P L : ℝ} (hr : Record H P L) (g : Laws H c) (ht : Flat μ H.tuned a)
    (ha : 0 < a) : UniformAgreement φ μ ↔ Sparse H μ := by
  refine ⟨?_,fun hs => (hs.agree g ha.le ht).uniform g ha⟩
  intro hu
  let A := byTime φ P L 1
  have ho : Observation φ A (distribution 1) := at_time hr zero_lt_one
  have hv : Tendsto (fun R => conditional μ φ (A R) R - conditional volume φ (A R) R)
      (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hu ε he,ho.event] with R h hb
    rw [Real.dist_eq,sub_zero]
    exact h _ hb.2 hb.1
  apply (ho.test g ht ha).mp
  have hl := hv.add ho.seen
  rw [zero_add] at hl
  exact hl.congr fun R => sub_add_cancel _ _

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
