module

public import ThreeBody.EscapeSet

/-! # A global increasing inverse for a proper regularization clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

/-- A two-sided linear growth estimate is sufficient for onto-ness.
Neither the clock rate nor its reciprocal needs a uniform lower bound. -/
theorem inverse_primitive {f τ : ℝ → ℝ} {K : ℝ}
    (hτ : ∀ t, HasDerivAt τ (f t) t) (h₀ : τ 0 = 0)
    (hp : ∀ t, 0 < f t) (hk : 0 ≤ K)
    (hu : ∀ t ≥ 0, t ≤ K*(1+τ t))
    (hl : ∀ t ≥ 0, t ≤ K*(1-τ (-t))) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMono σ ∧ Function.Surjective σ ∧
      Function.LeftInverse σ τ ∧ Function.RightInverse σ τ ∧
      ∀ t, HasDerivAt σ (f (σ t))⁻¹ t := by
  have hc : Continuous τ := continuous_iff_continuousAt.mpr fun t => (hτ t).continuousAt
  have hm : StrictMono τ := strictMono_of_deriv_pos fun t => by
    rw [(hτ t).deriv]
    exact hp _
  have hs : Function.Surjective τ := by
    intro t
    let r := K*(1+|t|)+1
    have hr : 0 ≤ r := by unfold r; positivity
    apply intermediate_value_univ (-r) r hc
    constructor
    · by_contra! h
      have he : 1-τ (-r) ≤ 1+|t| := by linarith only [h,neg_le_abs t]
      exact (lt_add_one _).not_ge
        ((hl _ hr).trans (mul_le_mul_of_nonneg_left he hk))
    · by_contra! h
      have he : 1+τ r ≤ 1+|t| := by linarith only [h,le_abs_self t]
      exact (lt_add_one _).not_ge
        ((hu _ hr).trans (mul_le_mul_of_nonneg_left he hk))
  let e := hm.orderIsoOfSurjective τ hs
  have hi : Function.LeftInverse e.symm τ := e.symm_apply_apply
  have hj : Function.RightInverse e.symm τ := e.apply_symm_apply
  refine ⟨e.symm,by simpa only [h₀] using hi 0,e.symm.strictMono,e.symm.surjective,hi,hj,?_⟩
  intro t
  have hh : τ ∘ e.symm =ᶠ[𝓝 t] id := Eventually.of_forall hj
  simpa only [one_div] using HasDerivAt.of_comp_left e.symm.continuous.continuousAt
    (hτ _) (hasDerivAt_id t) (hp _).ne' hh

theorem physical_clock {f : ℝ → ℝ} {K : ℝ}
    (hf : Continuous f) (hp : ∀ t, 0 < f t) (hk : 0 ≤ K)
    (hu : ∀ t ≥ 0, t ≤ K * (1 + ∫ u in (0:ℝ)..t, f u))
    (hl : ∀ t ≥ 0, t ≤ K * (1 + ∫ u in (0:ℝ)..t, f (-u))) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMono σ ∧ Function.Surjective σ ∧
      (∀ t, σ (∫ u in (0:ℝ)..t, f u) = t) ∧
      (∀ t, (∫ u in (0:ℝ)..σ t, f u) = t) ∧
      ∀ t, HasDerivAt σ (f (σ t))⁻¹ t := by
  let τ (t : ℝ) := ∫ u in (0:ℝ)..t, f u
  have hd (t : ℝ) : HasDerivAt τ (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  refine inverse_primitive hd (by simp) hp hk hu ?_
  intro t ht
  have h := hl t ht
  rw [intervalIntegral.integral_comp_neg f,neg_zero,intervalIntegral.integral_symm,
    ← sub_eq_add_neg] at h
  exact h

theorem invert_clock {f : ℝ → ℝ} {K : ℝ}
    (hf : Continuous f) (hp : ∀ t, 0 < f t) (hk : 0 ≤ K)
    (hu : ∀ t ≥ 0, t ≤ K * (1 + ∫ u in (0:ℝ)..t, f u))
    (hl : ∀ t ≥ 0, t ≤ K * (1 + ∫ u in (0:ℝ)..t, f (-u))) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ StrictMono σ ∧ Function.Surjective σ ∧
      ∀ t, HasDerivAt σ (f (σ t))⁻¹ t := by
  obtain ⟨σ,h₀,hm,hs,_,_,hd⟩ := physical_clock hf hp hk hu hl
  exact ⟨σ,h₀,hm,hs,hd⟩

end ThreeBody.Release.Escape
