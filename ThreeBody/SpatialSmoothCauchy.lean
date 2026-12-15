module

public import ThreeBody.SpatialSmoothSlope

/-! # A Cauchy criterion for strict differentiability and approximation by slopes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
variable {g : ℝ → X}

lemma strict_of_small [CompleteSpace X]
    (h : ∀ ε > 0, ∃ S ∈ off k, ∀ p ∈ S, ∀ q ∈ S, ‖quot g p - quot g q‖ < ε) :
    ∃ v, HasStrictDerivAt g v k := by
  simp only [strict]
  rw [←cauchy_map_iff_exists_tendsto]
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨S,hS,hb⟩ := h ε he
  refine ⟨quot g '' S, image_mem_map hS,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  rw [dist_eq_norm]
  exact hb p hp q hq

lemma strict_approx [CompleteSpace X]
    (h : ∀ ε > 0, ∃ f : ℝ → X, (∃ v, HasStrictDerivAt f v k) ∧
      ∀ᶠ p in off k, ‖quot g p - quot f p‖ ≤ ε) :
    ∃ v, HasStrictDerivAt g v k := by
  apply strict_of_small
  intro ε he
  have hu : 0 < ε/5 := by positivity
  obtain ⟨f,⟨v,hv⟩,hf⟩ := h (ε/5) hu
  have hh := Metric.tendsto_nhds.mp (strict.mp hv) (ε/5) hu
  have hd : ∀ᶠ p in off k, ‖quot g p - v‖ < ε/2 := by
    filter_upwards [hf,hh] with p hp hi
    rw [dist_eq_norm] at hi
    linarith only [hp,hi,he,norm_sub_le_norm_sub_add_norm_sub (quot g p) (quot f p) v]
  refine ⟨_,hd,?_⟩
  intro p hp q hq
  change ‖quot g p - v‖ < ε/2 at hp
  change ‖quot g q - v‖ < ε/2 at hq
  rw [norm_sub_rev] at hq
  linarith only [hp,hq,norm_sub_le_norm_sub_add_norm_sub (quot g p) v (quot g q)]

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
