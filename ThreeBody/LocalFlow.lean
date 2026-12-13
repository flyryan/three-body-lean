module

public import ThreeBody.UniformFlow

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
  obtain ⟨T,hT,f,_,h⟩ := flow_family hf hp
  exact ⟨T,hT,h.mono fun y hy => ⟨f y,hy⟩⟩

end ThreeBody.Release
