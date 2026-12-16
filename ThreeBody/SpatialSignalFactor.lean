module

public import ThreeBody.SpatialSignalRoot
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Extracting the finite nonzero order of an increasing analytic clock -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {f : ℝ → ℝ} {x : ℝ}

theorem vanishing_order (hf : AnalyticAt ℝ f x)
    (hr : ∀ᶠ t in 𝓝[>] x, f x < f t) :
    ∃ (n : ℕ) (g : ℝ → ℝ), n ≠ 0 ∧ AnalyticAt ℝ g x ∧ 0 < g x ∧
      ∀ᶠ t in 𝓝 x, f t - f x = (t-x)^n * g t := by
  have ha : AnalyticAt ℝ (fun t => f t - f x) x := hf.sub analyticAt_const
  have hn : ¬∀ᶠ t in 𝓝 x, f t - f x = 0 := by
    intro h
    obtain ⟨t,h₁,h₂⟩ := (hr.and (h.filter_mono nhdsWithin_le_nhds)).exists
    exact h₁.ne' (sub_eq_zero.mp h₂)
  obtain ⟨n,g,hg,h₀,he⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hw : ∀ᶠ t in 𝓝 x, f t - f x = (t-x)^n * g t := he
  refine ⟨n,g,?_,hg,?_,hw⟩
  · intro h
    have hh := hw.self_of_nhds
    rw [h,pow_zero,one_mul,sub_self] at hh
    exact h₀ hh.symm
  rcases lt_or_gt_of_ne h₀ with hl|hl
  · have hu : ∀ᶠ t in 𝓝 x, g t < 0 := hg.continuousAt.eventually (gt_mem_nhds hl)
    obtain ⟨t,ht,hx,hh,hk⟩ := (hr.and (eventually_mem_nhdsWithin.and
      ((hw.and hu).filter_mono nhdsWithin_le_nhds))).exists
    exact False.elim ((sub_pos.mpr ht).not_ge (hh.le.trans
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr (le_of_lt hx)) _) hk.le)))
  exact hl

theorem normalized (hf : AnalyticAt ℝ f x) (hr : ∀ᶠ t in 𝓝[>] x, f x < f t) :
    ∃ (n : ℕ) (h : ℝ → ℝ), n ≠ 0 ∧ AnalyticAt ℝ h x ∧ h x = 0 ∧
      deriv h x ≠ 0 ∧ ∀ᶠ t in 𝓝 x, f t - f x = (h t)^n := by
  obtain ⟨n,g,hn,hg,hp,he⟩ := vanishing_order hf hr
  obtain ⟨w,hw,h₀,hw'⟩ := root_at hg hp hn
  refine ⟨n,fun t => (t-x)*w t,hn,(analyticAt_id.sub analyticAt_const).mul hw,
    by simp,?_,?_⟩
  · have hd := ((hasDerivAt_id' x).sub_const x).fun_mul hw.hasStrictDerivAt.hasDerivAt
    rw [hd.deriv]
    simpa using h₀.ne'
  filter_upwards [he,hw'] with t ht ht'
  rw [mul_pow,ht',ht]

end ThreeBody.Space.Signal
