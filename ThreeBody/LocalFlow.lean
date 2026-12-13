module

public import Mathlib.Analysis.ODE.ExistUnique

/-! # A common time interval inside a prescribed open neighborhood

A single time and a single neighborhood of starting points work for
all the trajectories. This lets us perturb a symmetric reference state
without assuming a numerical error estimate.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ThreeBody.Release

theorem flow_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, ∃ z : ℝ → E, z 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z t) ∧ HasDerivAt z (F (z t)) t := by
  obtain ⟨ε,he,a,r,L,K,hr,h⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α,ha,hc⟩ := (h 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hh := closedBall_mem_nhds x (show (0:ℝ) < (r:ℝ) by exact_mod_cast hr)
  have ht : (0:ℝ) ∈ Ioo (0-ε) (0+ε) := ⟨by linarith,by linarith⟩
  have hb := prod_mem_nhds hh (Icc_mem_nhds ht.1 ht.2)
  have htend : Tendsto α (𝓝 (x,0)) (𝓝 x) := by
    have hα : α (x,0) = x := (ha x (mem_of_mem_nhds hh)).1
    simpa only [ContinuousAt,hα] using (hc (x,0) (mem_of_mem_nhds hb)).continuousAt hb
  obtain ⟨U,hU,V,hV,huv⟩ := mem_nhds_prod_iff.mp (htend.eventually hp)
  obtain ⟨l,b,h₀,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (isOpen_Ioo.mem_nhds ht))
  refine ⟨b/2,half_pos h₀.2,?_⟩
  filter_upwards [hU,hh] with y hy hy'
  refine ⟨fun t => α (y,t),(ha y hy').1,?_⟩
  intro t ht'
  have hv := h₁ (show t ∈ Ioo l b from
    ⟨h₀.1.trans_le ht'.1,ht'.2.trans_lt (half_lt_self h₀.2)⟩)
  exact ⟨huv (show (y,t) ∈ U ×ˢ V from ⟨hy,hv.1⟩),
    ((ha y hy').2 t (Ioo_subset_Icc_self hv.2)).hasDerivAt (Icc_mem_nhds hv.2.1 hv.2.2)⟩

end ThreeBody.Release
