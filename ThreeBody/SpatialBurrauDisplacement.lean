module

public import ThreeBody.SpatialBurrauClassical

/-! # An integrable derivative bound with a quantitative limit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {m : ℝ → X}
  {g₀ : ℝ → ℝ}

/-- Control the displacement of a vector using a remaining scalar budget.
Project onto the final displacement, avoiding derivatives of a norm at zero. -/
lemma displacement (hst : s ≤ t)
    (h : ∀ a ∈ Icc s t, ∃ b d, HasDerivAt m b a ∧ HasDerivAt g₀ d a ∧ ‖b‖ ≤ -d) :
    ‖m t - m s‖ ≤ g₀ s - g₀ t := by
  let W := m t - m s
  have proj (V : X) : ⟪V,m t⟫ + ‖V‖*g₀ t ≤ ⟪V,m s⟫ + ‖V‖*g₀ s := by
    apply neg_le_neg_iff.mp
    apply increase (p₀ := fun a => -(⟪V,m a⟫ + ‖V‖*g₀ a)) hst
    intro a ha
    obtain ⟨b,d,hb,hd,hbd⟩ := h a ha
    have k : HasDerivAt (fun x => ⟪V,m x⟫) ⟪V,b⟫ a := by
      simpa using (hasDerivAt_const a V).inner ℝ hb
    refine ⟨_,(k.add (hd.const_mul ‖V‖)).neg,?_⟩
    have hk := ((le_abs_self _).trans (abs_real_inner_le_norm V b)).trans
      (mul_le_mul_of_nonneg_left hbd (norm_nonneg V))
    linarith only [hk]
  by_cases hw : W = 0
  · have H := increase (p₀ := fun x => -g₀ x) hst (by
      intro a ha
      obtain ⟨b,d,_,hd,k⟩ := h a ha
      exact ⟨_,hd.neg,(norm_nonneg b).trans k⟩)
    change ‖W‖ ≤ _
    rw [hw,norm_zero]
    linarith only [H]
  have he : ⟪W,m t⟫ - ⟪W,m s⟫ = ‖W‖^2 := by
    rw [←inner_sub_right]; exact real_inner_self_eq_norm_sq W
  change ‖W‖ ≤ _
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hw)
  linarith only [he,proj W]

omit [InnerProductSpace ℝ X] in
/-- A tail estimate on any pair of times gives a limit and a checked
distance from the value at any finite time to that limit. -/
theorem limit_control [CompleteSpace X] (hg : Tendsto g₀ atTop (𝓝 0))
    (h : ∀ s t : ℝ, T ≤ s → s ≤ t → ‖m t - m s‖ ≤ g₀ s) :
    ∃ V : X, Tendsto m atTop (𝓝 V) ∧ ∀ t ≥ T, ‖V - m t‖ ≤ g₀ t := by
  have hc : Cauchy (map m atTop) := by
    apply Metric.cauchy_iff.mpr
    refine ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨a,ha⟩ := eventually_atTop.1 ((hg.eventually (gt_mem_nhds hε)).and
      (eventually_ge_atTop T))
    refine ⟨m '' Ici a, image_mem_map (Ici_mem_atTop a),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rcases le_total x y with hxy|hxy
    · rw [dist_comm,dist_eq_norm]
      exact (h x y (ha x hx).2 hxy).trans_lt (ha x hx).1
    rw [dist_eq_norm]
    exact (h y x (ha y hy).2 hxy).trans_lt (ha y hy).1
  obtain ⟨V,hV⟩ := cauchy_iff_exists_le_nhds.mp hc
  have hv : Tendsto m atTop (𝓝 V) := hV
  refine ⟨V,hv,fun t ht => le_of_tendsto (hv.sub_const (m t)).norm ?_⟩
  filter_upwards [eventually_ge_atTop t] with u hu
  exact h _ _ ht hu

end Burrau

end ThreeBody.Space
