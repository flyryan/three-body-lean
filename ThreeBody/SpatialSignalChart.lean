module

public import ThreeBody.SpatialSignalBranch

/-! # Reading an analytic observation in physical time at a stationary clock -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

variable {φ f : ℝ → ℝ} {x : ℝ} {s : Set ℝ}

theorem branched_of_clock (hs : s ∈ 𝓝 x) (hc : ContinuousOn φ s)
    (hi : StrictMonoOn φ s) (hφ : AnalyticAt ℝ φ x)
    (hf : AnalyticAt ℝ (fun t => f (φ t)) x) : Branched f (φ x) := by
  have hr : ∀ᶠ t in 𝓝[>] x, φ x < φ t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs, self_mem_nhdsWithin] with t ht h
    exact hi (mem_of_mem_nhds hs) ht h
  obtain ⟨n,h,hn,ha,hx,hd,he⟩ := normalized hφ hr
  refine ⟨n,hn,?_,?_⟩
  · have hh := ha.hasStrictDerivAt.map_nhds_eq hd
    rw [hx] at hh
    have h₁ := clock_map (φ:=fun u => φ u - φ x)
      (hc.sub continuousOn_const) (fun _ ht _ hu hv => sub_lt_sub_right (hi ht hu hv) _) hs
    rw [sub_self] at h₁
    nth_rw 1 [←hh]
    rw [map_map]
    suffices hh : map ((fun u : ℝ => u ^ n) ∘ h) (𝓝 x) =
        map (fun u => φ u - φ x) (𝓝 x) from hh.trans h₁
    exact Filter.map_congr (he.mono fun _ he' => he'.symm)
  obtain ⟨k,hk,hk₀,hk₁⟩ := inverse_at ha hd
  rw [hx] at hk hk₀ hk₁
  have hg := hf
  rw [←hk₀] at hg
  apply (hg.comp hk).congr
  filter_upwards [hk₁,hk.continuousAt.eventually (hk₀.symm ▸ he : ∀ᶠ t in 𝓝 (k 0),
    φ t - φ x = h t ^ n)] with t ht hh
  simp only [Function.comp_apply]
  rw [ht] at hh
  rw [←hh,add_sub_cancel]

end ThreeBody.Space.Signal
