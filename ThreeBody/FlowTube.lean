module

public import Mathlib.Analysis.ODE.ExistUnique

/-! # An ordinary local flow with continuous dependence at every interior initial state

A single time and a single neighborhood of starting points work for
all the trajectories. This lets us perturb a symmetric reference state
without assuming a numerical error estimate.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ThreeBody.Release

theorem flow_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t ∧
        ContinuousAt (fun u => z u t) y := by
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
  refine ⟨b/2,half_pos h₀.2,fun y t => α (y,t),?_⟩
  have hb' := ball_mem_nhds x (show (0:ℝ) < (r:ℝ) by exact_mod_cast hr)
  filter_upwards [hU,hb'] with y hy hy'
  have hb'' := mem_of_superset (isOpen_ball.mem_nhds hy') ball_subset_closedBall
  have hy'' := mem_of_mem_nhds hb''
  refine ⟨(ha y hy'').1,?_⟩
  intro t ht'
  have hv := h₁ (show t ∈ Ioo l b from
    ⟨h₀.1.trans_le ht'.1,ht'.2.trans_lt (half_lt_self h₀.2)⟩)
  refine ⟨huv (show (y,t) ∈ U ×ˢ V from ⟨hy,hv.1⟩),
    ((ha y hy'').2 t (Ioo_subset_Icc_self hv.2)).hasDerivAt (Icc_mem_nhds hv.2.1 hv.2.2),?_⟩
  have hm := prod_mem_nhds hb'' (Icc_mem_nhds hv.2.1 hv.2.2)
  have hα := (hc (y,t) (mem_of_mem_nhds hm)).continuousAt hm
  exact ContinuousAt.comp (x := y) (f := fun u : E => (u,t)) hα
    (show ContinuousAt (fun u : E => (u,t)) y by fun_prop)

end ThreeBody.Release
