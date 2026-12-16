module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # A local real analytic root of a positive function -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {f g : ℝ → ℝ} {x : ℝ} {n : ℕ}

theorem inverse_at (hf : AnalyticAt ℝ f x) (hd : deriv f x ≠ 0) :
    ∃ g, AnalyticAt ℝ g (f x) ∧ g (f x) = x ∧
      ∀ᶠ v in 𝓝 (f x), f (g v) = v := by
  exact ⟨_,hf.analyticAt_localInverse hd,
    (hf.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds,
    hf.hasStrictDerivAt.eventually_right_inverse hd⟩

lemma root_at (hg : AnalyticAt ℝ g x) (hv : 0 < g x) (hn : n ≠ 0) :
    ∃ w, AnalyticAt ℝ w x ∧ 0 < w x ∧ ∀ᶠ u in 𝓝 x, (w u)^n = g u := by
  let b := (g x)^((n:ℝ)⁻¹)
  have hb : 0 < b := Real.rpow_pos_of_pos hv _
  have he : b^n = g x := Real.rpow_inv_natCast_pow hv.le hn
  have hp : AnalyticAt ℝ (fun t : ℝ => t^n) b := analyticAt_id.pow _
  have hd : deriv (fun t : ℝ => t^n) b ≠ 0 := by
    rw [(hasDerivAt_pow n b).deriv]
    exact mul_ne_zero (by exact_mod_cast hn) (pow_ne_zero _ hb.ne')
  obtain ⟨k,hk,h₀,h₁⟩ := inverse_at hp hd
  rw [he] at hk h₀ h₁
  exact ⟨k ∘ g,hk.comp hg,by simpa only [Function.comp_apply,h₀] using hb,
    hg.continuousAt.eventually h₁⟩

end ThreeBody.Space.Signal
