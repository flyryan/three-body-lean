module

public import ThreeBody.SpatialWeightErrors

/-! # Every subevent follows from a single leading coefficient -/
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
/-- A single estimate works for each choice of measurable subevents,
including ones chosen differently at every distance. -/
def Agreement (φ : ℝ → ℝ) (μ : Measure ℝ) (a : ℝ) : Prop :=
  ∀ A, Event φ A → Tendsto
    (fun R => (μ.real (A R) - a*volume.real (A R))/R^((1:ℝ)/3)) (𝓝[>] 0) (𝓝 0)

lemma pointwise {A : ℝ → Set ℝ} (g : Laws H c) (ha : 0 ≤ a) (ht : Flat μ H.tuned a)
    (hA : Event φ A)
    (hu : ∀ ε > (0:ℝ), ∀ᶠ R : ℝ in 𝓝[>] 0,
      (μ.real (A R) - a*volume.real (A R))/R^((1:ℝ)/3) < ε) :
    Tendsto (fun R => (μ.real (A R) - a*volume.real (A R))/R^((1:ℝ)/3)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hu ε he,deficit g ha ht hA he] with R hp hn
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨by rw [neg_lt,←neg_div,neg_sub];exact hn,hp⟩

lemma Sparse.agree (hs : Sparse H μ) (g : Laws H c) (ha : 0 ≤ a)
    (ht : Flat μ H.tuned a) : Agreement φ μ a :=
  fun _ h => pointwise g ha ht h fun _ he => surplus g ha ht hs h he

omit [IsFiniteMeasure μ] in
lemma Agreement.rate (hu : Agreement φ μ a) (g : Laws H c) : Rate H c μ a := by
  have ht := (hu _ (total H)).add ((close_length g).const_mul a)
  rw [zero_add] at ht
  refine ht.congr fun R => ?_
  rw [sub_div,mul_div_assoc,sub_add_cancel]

lemma Rate.agree (hr : Rate H c μ a) (g : Laws H c) (ha : 0 ≤ a)
    (ht : Flat μ H.tuned a) : Agreement φ μ a := by
  intro A hA
  apply pointwise g ha ht hA
  intro ε he
  have h₁ := hr.sub ((close_length g).const_mul a)
  rw [show 3*(c/quadratic H)^((1:ℝ)/3) = constant H c from rfl,sub_self] at h₁
  have h₂ := deficit g ha ht (hA.complement H) (show 0 < ε/2 by positivity)
  filter_upwards [h₁.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),h₂,hA] with R hp hn h
  rw [measureReal_sdiff h.2 h.1 (close_finite φ R), measureReal_sdiff h.2 h.1] at hn
  have hx := add_lt_add hp hn
  change μ.real (close φ R)/R^((1:ℝ)/3) - a*(volume.real (close φ R)/R^((1:ℝ)/3)) +
    _ < ε/2+ε/2 at hx
  rw [add_halves] at hx
  refine lt_of_eq_of_lt ?_ hx
  ring

end Tidal.Shooting.Slow.Weight

end ThreeBody.Space
