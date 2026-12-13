module

public import ThreeBody.FlyJoin

/-! # A globally invertible clock for the two escaping ends -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z : ℝ → Phase}
namespace Voyage
variable (H : Voyage d z)
include H

lemma close (t : ℝ) : near d (z t) := by
  rcases le_total 0 t with ht|ht
  · exact H.front.chamber t ht
  have hh := H.back.chamber (-t) (neg_nonneg.mpr ht)
  rw [neg_neg] at hh
  exact close_neg.mp hh

lemma bounded : ∃ L, ∀ t, length (z t) ≤ L := by
  obtain ⟨A,hA⟩ := H.front.bounded
  obtain ⟨B,hB⟩ := H.back.bounded
  refine ⟨max A B,fun t => ?_⟩
  rcases le_total 0 t with ht|ht
  · exact le_max_of_le_left (hA t ht)
  have hh := hB (-t) (neg_nonneg.mpr ht)
  rw [neg_neg] at hh
  exact le_max_of_le_right hh

lemma past : Tendsto (fun t => ‖outer (z t)‖) atBot atTop := by
  have hh := H.back.far.comp (tendsto_neg_atBot_atTop (G := ℝ))
  simpa only [Function.comp_def,outer,mirror,neg_neg,norm_neg] using hh

lemma length_cont : Continuous (length ∘ z) :=
  (show Continuous length by unfold length root; fun_prop).comp
    (continuous_iff_continuousAt.mpr fun t => (H.complete.deriv t).continuousAt)

theorem clock : ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMono σ ∧ Function.Surjective σ ∧
    ∀ t, HasDerivAt σ (length (z (σ t)))⁻¹ t := by
  let f := length ∘ z
  have hp (t : ℝ) : 0 < f t := H.safe _
  obtain ⟨A,hA,a⟩ := H.front.cost H.length_cont (fun _ _ => (hp _).le) (fun _ _ => rfl)
  have hc : Continuous (fun t => f (-t)) := H.length_cont.comp continuous_neg
  obtain ⟨B,_,b⟩ := H.back.cost hc (fun _ _ => (hp _).le) (fun _ _ => rfl)
  refine invert_clock H.length_cont hp (hA.le.trans (le_max_left A B)) ?_ ?_
  · intro t ht
    exact (a t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (intervalIntegral.integral_nonneg ht fun _ _ => (hp _).le)))
  intro t ht
  exact (b t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (add_nonneg zero_le_one (intervalIntegral.integral_nonneg ht fun _ _ => (hp _).le)))

end Voyage

end ThreeBody.Release.Escape.Lift
