module

public import ThreeBody.SpatialSignalChart

/-! # Comparing two records after one power substitution -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {f g : ℝ → ℝ} {x : ℝ}

theorem Branched.common (hf : Branched f x) (hg : Branched g x) :
    ∃ n : ℕ, n ≠ 0 ∧ map (fun u : ℝ => u^n) (𝓝 0) = 𝓝 0 ∧
      AnalyticAt ℝ (fun u : ℝ => f (x + u^n)) 0 ∧
      AnalyticAt ℝ (fun u : ℝ => g (x + u^n)) 0 := by
  obtain ⟨a,ha,ma,hf⟩ := hf
  obtain ⟨b,hb,mb,hg⟩ := hg
  have lift (h : ℝ → ℝ) (l k : ℕ) (hl : l ≠ 0)
      (hh : AnalyticAt ℝ (fun u : ℝ => h (x + u^k)) 0) :
      AnalyticAt ℝ (fun u : ℝ => h (x + u^(l*k))) 0 := by
    have ht : AnalyticAt ℝ (fun u : ℝ => u^l) 0 := analyticAt_id.pow _
    have hu : AnalyticAt ℝ (fun u : ℝ => h (x + u^k)) ((0:ℝ)^l) := by
      rwa [zero_pow hl]
    simpa only [Function.comp_def,pow_mul] using hu.comp (f:=fun u : ℝ => u^l) ht
  refine ⟨a*b,mul_ne_zero ha hb,?_,by rw [mul_comm];exact lift f b a hb hf,
    lift g a b ha hg⟩
  have hm := congrArg (map (fun u : ℝ => u^b)) ma
  rw [map_map,mb] at hm
  simpa only [Function.comp_def,pow_mul] using hm

lemma translated {n : ℕ} (hm : map (fun u : ℝ => u^n) (𝓝 0) = 𝓝 0) (x : ℝ) :
    map (fun u : ℝ => x+u^n) (𝓝 0) = 𝓝 x := by
  have ht := clock_map (φ:=fun u : ℝ => x+u)
    (continuous_const.add continuous_id).continuousOn
    (fun _ _ _ _ he => add_lt_add_right he _) (univ_mem (f:=𝓝 (0:ℝ)))
  have hh := congrArg (map (fun u : ℝ => x+u)) hm
  rw [map_map,ht,add_zero] at hh
  exact hh

end ThreeBody.Space.Signal
