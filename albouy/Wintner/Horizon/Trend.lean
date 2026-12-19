module

public import Horizon.Drift

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {q v h : ℝ → ℝ} {a b : ℝ}

structure Trend (q v h : ℝ → ℝ) (b a : ℝ) : Prop where
  pos : ∀ᶠ t in atTop, HasDerivAt q (v t) t
  vel : ∀ᶠ t in atTop, HasDerivAt v (h t / t / t) t
  approach : Tendsto (fun t => q t/t) atTop (𝓝 b)
  force : Tendsto h atTop (𝓝 a)

lemma Trend.limit (f : Trend q v h b a) :
    Tendsto v atTop (𝓝 b) ∧ Tendsto (fun t => t*(v t-b)) atTop (𝓝 (-a)) := by
  obtain ⟨y,l,m⟩ := first_tail f.vel f.force
  have hb := tendsto_nhds_unique f.approach
    (show Tendsto (fun t => q t/t) atTop (𝓝 y) from by
      simpa using (slope f.pos m).lim.add_const y)
  subst y
  exact ⟨l,m⟩

lemma Trend.rate (f : Trend q v h b a) : Quick 1 (fun t => q t/t-b) :=
  slope f.pos f.limit.2

def intercept (q v : ℝ → ℝ) (a : ℝ) : ℝ → ℝ :=
  fun t => q t - t*v t + a*Real.log t

lemma Trend.intercept_deriv (f : Trend q v h b a) :
    ∀ᶠ t in atTop, HasDerivAt (intercept q v a) ((a-h t)/t) t := by
  filter_upwards [f.pos,f.vel,eventually_gt_atTop 0] with t x y e
  unfold intercept
  convert (x.fun_sub ((hasDerivAt_id' t).fun_mul y)).fun_add
    ((Real.hasDerivAt_log e.ne').const_mul a) using 1
  field_simp
  ring

lemma Trend.intercept_limit (f : Trend q v h b a) (k : Quick 1 (fun t => h t-a)) :
    ∃ s, Tendsto (intercept q v a) atTop (𝓝 s) := by
  have d : Tendsto (fun t => t^(1/2:ℝ) * (t*((a-h t)/t))) atTop (𝓝 0) := by
    refine (show Tendsto (fun t => -((√t)^1 * (h t-a))) atTop (𝓝 0) from
      by simpa using (show Tendsto _ _ _ from k).neg).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t e
    rw [←Real.sqrt_eq_rpow,pow_one,mul_div_cancel₀ _ e.ne']
    ring
  obtain ⟨s,l⟩ := integrated (r:=1/2) (by norm_num) f.intercept_deriv d
  have u : Quick 1 (fun t => intercept q v a t-s) := by
    simpa [Quick,Real.sqrt_eq_rpow] using l
  exact ⟨s,by simpa using u.lim.add_const s⟩

lemma Trend.constant (f : Trend q v h b a) (k : Quick 1 (fun t => h t-a)) :
    ∃ c, Tendsto (fun t => q t-t*b+a*Real.log t) atTop (𝓝 c) := by
  obtain ⟨s,y⟩ := f.intercept_limit k
  refine ⟨s+ -a,(y.add f.limit.2).congr' <| Eventually.of_forall fun t => ?_⟩
  unfold intercept
  ring

end Horizon
