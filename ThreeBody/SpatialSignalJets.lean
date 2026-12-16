module

public import ThreeBody.SpatialSignalFlat

/-! # A smooth scalar germ on an analytic clock is determined by its derivatives -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {r s : ℝ → ℝ} {x : ℝ}

lemma analytic_flat (h : AnalyticAt ℝ r 0)
    (hb : ∀ n : ℕ, ∀ᶠ y in 𝓝 (0:ℝ), ‖r y‖ ≤ ‖y‖^n) :
    ∀ᶠ y in 𝓝 (0:ℝ), r y = 0 := by
  by_contra hn
  obtain ⟨k,g,hg,h₀,he⟩ := h.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have he' : ∀ᶠ y in 𝓝 (0:ℝ), r y = (y-0)^k * g y := he
  have ht : ∀ᶠ y in 𝓝[≠] (0:ℝ), ‖g y‖ ≤ ‖y‖ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (he'.and (hb (k+1))),self_mem_nhdsWithin]
      with y hy hne
    obtain ⟨hy,hy'⟩ := hy
    rw [hy,sub_zero,norm_mul,norm_pow,pow_succ] at hy'
    exact le_of_mul_le_mul_left hy' (pow_pos (norm_pos_iff.mpr hne) _)
  have hle : ‖g 0‖ ≤ ‖(0:ℝ)‖ := le_of_tendsto_of_tendsto
    hg.continuousAt.norm.continuousWithinAt.tendsto
    continuousAt_id.norm.continuousWithinAt.tendsto ht
  exact (norm_pos_iff.mpr h₀).not_ge (by simpa using hle)

theorem from_jet (hr : Branched r x) (hs : Branched s x)
    (h₁ : SmoothAt r x) (h₂ : SmoothAt s x)
    (he : ∀ k, iteratedDeriv k r x = iteratedDeriv k s x) : r =ᶠ[𝓝 x] s := by
  obtain ⟨n,hn,hm,ha,hb⟩ := hr.common hs
  have ht := translated hm x
  change ∀ᶠ y in 𝓝 x, r y = s y
  rw [←ht,Filter.eventually_map]
  apply Eventually.mono (analytic_flat (ha.sub hb) ?_) (fun _ hu => sub_eq_zero.mp hu)
  intro k
  have hk := flat h₁ h₂ he k
  rw [←ht, Filter.eventually_map] at hk
  filter_upwards [hk, Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with y hy h₀
  rw [add_sub_cancel_left,norm_pow] at hy
  have hm' : ‖y‖ ≤ 1 := by
    simpa [Metric.mem_ball,dist_zero_right] using (Metric.mem_ball.mp h₀).le
  exact hy.trans (pow_le_pow_left₀ (by positivity)
    (pow_le_of_le_one (norm_nonneg _) hm' hn) k)

end ThreeBody.Space.Signal
