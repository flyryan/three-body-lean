module

public import ThreeBody.SpatialSmoothLocal

/-! # One bound on all two-launch secants up to the terminal time -/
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

/-- The quotients here use the same pair of launches at every time. -/
lemma quotients :
    ∃ B > 0, ∀ᶠ p in off k, ∀ t ∈ Icc 0 T, ‖quot (fun a => z a t) p‖ ≤ B := by
  obtain ⟨K,hK,hF⟩ := H.model
  obtain ⟨δ,hd,hg⟩ := hF 1 one_pos
  obtain ⟨v,hv⟩ := H.starts
  have hv' := Metric.tendsto_nhds.mp (strict.mp hv) 1 one_pos
  refine ⟨(‖v‖+1)*exp ((K+1)*T),by positivity,?_⟩
  filter_upwards [both (H.together hd),hv'] with p hp hi
  intro t ht
  have he := distance hg hp.1.1 hp.2.1.1 ht
    (fun s hs => hp.1.2 s ⟨hs.1,hs.2.le.trans ht.2⟩)
    (fun s hs => hp.2.1.2 s ⟨hs.1,hs.2.le.trans ht.2⟩)
  have h₀ : ‖quot (fun a => z a 0) p‖ ≤ ‖v‖+1 :=
    by rw [dist_eq_norm] at hi;linarith only [hi,norm_sub_norm_le (quot (fun a => z a 0) p) v]
  have hh := mul_le_mul h₀ (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ K+1))) (exp_pos _).le (by positivity)
  apply le_trans _ hh
  simp only [quot,norm_smul]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end Family

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
