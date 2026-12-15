module

public import ThreeBody.SpatialSmoothBudget

/-! # Strict differentiability of the finite-time flow along a family of launches -/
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
namespace Family
variable (H : Family F z k T)
include H

theorem terminal [CompleteSpace X] : ∃ v, HasStrictDerivAt (fun a => z a T) v k := by
  obtain ⟨K,hK,hF⟩ := H.model
  obtain ⟨B,hB,hq⟩ := H.quotients
  obtain ⟨v,hv⟩ := H.starts
  apply strict_of_small
  intro ε he
  obtain ⟨η,hη,hsmall⟩ := budget hK he T B
  obtain ⟨δ,hd,hmodel⟩ := hF η hη
  have hi := Metric.tendsto_nhds.mp (strict.mp hv) η hη
  let P := fun (p : ℝ × ℝ) =>
    (∀ t ∈ Icc 0 T, HasDerivAt (flowQuot z p) (rateQuot F z p t) t) ∧
    ‖flowQuot z p 0-v‖ < η ∧
    (∀ t ∈ Icc 0 T, ‖flowQuot z p t‖ ≤ B) ∧
    (∀ t ∈ Icc 0 T, z p.1 t ∈ Metric.ball (z k t) δ ∧ z p.2 t ∈ Metric.ball (z k t) δ)
  have hh : ∀ᶠ p in off k, P p := by
    filter_upwards [hq,hi,both (H.together hd)] with p hp hx hm
    rw [dist_eq_norm] at hx
    exact ⟨fun _ ht => flow_rate hm.1.1 hm.2.1.1 ht,hx,hp,
      fun t ht => ⟨hm.1.2 t ht,hm.2.1.2 t ht⟩⟩
  refine ⟨{p | P p},hh,?_⟩
  intro p hp q hq
  change P p at hp
  change P q at hq
  have h₀ : ‖flowQuot z p 0-flowQuot z q 0‖ ≤ 2*η := by
    have h := hq.2.1
    rw [norm_sub_rev] at h
    linarith only [hp.2.1,h,norm_sub_le_norm_sub_add_norm_sub (flowQuot z p 0) v (flowQuot z q 0)]
  refine lt_of_le_of_lt (compare_end hp.1 hq.1 H.time h₀ ?_) hsmall
  intro t ht
  obtain ⟨A,hA,ha⟩ := hmodel t ht
  have step (p : ℝ × ℝ) (h : P p) :
      ‖rateQuot F z p t - A (flowQuot z p t)‖ ≤ η*B :=
    (rate_error _ (ha _ (h.2.2.2 t ht).1 _ (h.2.2.2 t ht).2)).trans
      (mul_le_mul_of_nonneg_left (h.2.2.1 t ht) hη.le)
  exact compare_rates hA (step p hp) (step q hq)

end Family

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
