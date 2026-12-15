module

public import ThreeBody.SpaceFlyoutWaveOrigin

/-! # All normalized equations and launch conditions from the tuned Newtonian release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
/-- The state equation uses the physical pair clock s. The dots have been
multiplied by the local scale, which stays uniformly close to one. -/
structure Dynamics (W : ℝ → State) (s l : ℝ) : Prop where
  pos : 0 < l
  u : HasDerivAt (fun t => (W t).u) ((W s).du/(l:ℂ)) s
  v : HasDerivAt (fun t => (W t).v) ((W s).dv/(l:ℂ)) s
  Z : HasDerivAt (fun t => (W t).Z) ((W s).dZ/l) s
  S : HasDerivAt (fun t => (W t).S) ((W s).dS/l) s
  K : HasDerivAt (fun t => (W t).K) ((W s).dK/l) s

structure Track (p k : ℝ) (W : ℝ → State) (l j : ℝ → ℝ) : Prop where
  speed : 1 ≤ p
  start : W 0 = origin p k
  start_scale : l 0 = (frequency k)⁻¹
  start_spin : j 0 = k
  final : Tendsto j atTop (𝓝 0)
  scale_le : ∀ s ≥ 0, l s ≤ 100001/100000
  region : ∀ s ≥ 0, Region (W s) p (decay p s)
  dynamics : ∀ s ≥ 0, Dynamics W s (l s)
  scale : ∀ s ≥ 0, HasDerivAt l (W s).χ s
  torque : ∀ s ≥ 0, HasDerivAt j (W s).torque s

theorem reduction (H : Slow.selects p k) : ∃ W l j, Track p k W l j := by
  obtain ⟨o,ho⟩ := exists_outgoing H
  obtain ⟨q,hq,hl⟩ := ho.lift
  have ready (s : ℝ) (hs : 0 ≤ s) : o.Ready q k s :=
    ⟨hl s hs,ho.h_neg hs,ho.balance s hs⟩
  refine ⟨o.code q k,o.scale,o.j,ho.speed,ho.code_initial hq,ho.initial_scale,ho.j_initial,
    ho.final,fun s hs => ((ready s hs).scale_limits ho hs).2,
    fun s hs => (ready s hs).envelope ho hs,?_,fun s hs => (ready s hs).flow_scale,
    fun s hs => (ready s hs).flow_j⟩
  intro s hs
  have L := ready s hs
  exact ⟨L.pos,L.flow_u,L.flow_v,L.flow_Z,L.flow_S,L.flow_K⟩

end Tidal.Shooting.Wave

end ThreeBody.Space
