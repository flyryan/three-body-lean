module

public import ThreeBody.FlowTube

/-! # An ordinary local flow with continuous endpoint

A single time and a single neighborhood of starting points work for
all the trajectories. This lets us perturb a symmetric reference state
without assuming a numerical error estimate.
-/
@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ThreeBody.Release

theorem flow_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {x : E} {P : E → Prop} (hf : ContDiffAt ℝ 1 F x)
    (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ T : ℝ, 0 < T ∧ ∃ z : E → ℝ → E, ContinuousAt (fun y => z y T) x ∧
      ∀ᶠ y in 𝓝 x, z y 0 = y ∧
      ∀ t ∈ Icc 0 T, P (z y t) ∧ HasDerivAt (z y) (F (z y t)) t := by
  obtain ⟨T,hT,z,hz⟩ := flow_tube hf hp
  refine ⟨T,hT,z,(hz.self_of_nhds.2 T (right_mem_Icc.mpr hT.le)).2.2,?_⟩
  exact hz.mono fun y hy => ⟨hy.1,fun t ht => ⟨(hy.2 t ht).1,(hy.2 t ht).2.1⟩⟩

end ThreeBody.Release
