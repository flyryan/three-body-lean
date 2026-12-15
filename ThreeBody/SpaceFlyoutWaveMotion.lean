module

public import ThreeBody.SpaceFlyoutWaveBridge

/-! # Newton equations along the selected orbit -/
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
open Tilt RadialPhase
namespace Bridge
variable (g : Chosen p k D f) (H : Slow.Ray g.leg α)
include H

lemma law (hs : 0 ≤ s) : (transport f α g.leg.e).Law s := by
  let o := transport f α g.leg.e
  have ht := H.nonneg hs
  have ho := g.never ht
  have hp := plane_preserved g.run flat (flat_velocity _ _) (g.future ht)
  have hv := velocity_planar g.run flat (flat_velocity _ _) (g.future ht)
  have hy : HasDerivAt o.y ((o.r s:ℂ)*o.v s) s := by
    rw [show o.r s = lengthAt f (α s) from inner g H hs]
    have hq := clock_rate (xy_deriv (g.outskirts ht)) (H.rate s hs)
    exact hq
  have hr : 0 < o.R s := (show 0 < 500+24/100*p*s from by
    have ha := g.fast
    positivity).trans_le (far g H hs)
  refine ⟨?_,hr,?_,?_,?_,hy,?_,?_,norm_rate hy hr⟩
  · rw [inner g H hs]
    exact g.positive ht
  · rw [inner g H hs]
    change instant mass (mass.energyOf initial (Tilt.velocity p k)) f _ = ‖xy (pair (deriv f _))‖^2/2-_
    rw [instant_eq (g.physical ht) ho,xy_norm (pair_planar hv),specific,Kick.central]
    rfl
  · rw [inner g H hs]
    have hq := clock_rate (xy_deriv (pair_deriv (g.newton ht).1)) (H.rate s hs)
    exact hq
  · have hu := clock_rate (xy_deriv (pair_deriv (g.newton ht).2)) (H.rate s hs)
    rw [xy_accel hp] at hu
    rw [inner g H hs]
    exact hu
  · have hu := clock_rate (xy_deriv (Ejection.spectator_law g.run.flight
      (g.future ht) (g.tail.apart ht))) (H.rate s hs)
    rw [xy_outer hp] at hu
    rw [inner g H hs]
    exact hu
  · have hu := (Slow.energy_rate g.run.flight (g.future ht) ho).comp s (H.rate s hs)
    rw [←xy_dot (pair_planar hv),xy_perturb hp,mul_comm] at hu
    rw [inner g H hs]
    exact hu

lemma balance (hs : 0 ≤ s) :
    (transport f α e).H s = 3/4*(k-(transport f α e).j s) := by
  rw [area]
  have ht := H.nonneg hs
  rw [Orbit.H,transport,xy_det,g.exterior_area ht]
  change 3/4*(signed f 0-signed f (α s)) = _
  rw [g.launch.2.1]

end Bridge

end Tidal.Shooting.Wave

end ThreeBody.Space
