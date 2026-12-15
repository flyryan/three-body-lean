module

public import ThreeBody.SpaceFlyoutShiftExterior

/-! # The rescaled differential identities for an ordinary arc -/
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
open Tidal.Shooting.Slow Tidal.Shooting.Wave
namespace Tidal.Shooting.Shift
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
open Tilt RadialPhase
namespace Passage
variable (g : Arc p k D f) (H : Slow.Ray g.leg α)
include H

lemma inner (hs : 0 ≤ s) : (transport f α e).r s = lengthAt f (α s) :=
  xy_norm (pair_planar (plane_preserved g.run flat (flat_velocity _ _) (g.future (H.nonneg hs))))

lemma outer (hs : 0 ≤ s) : (transport f α e).R s = Detection.rho mass f (α s) :=
  xy_norm (flat_outer (plane_preserved g.run flat (flat_velocity _ _) (g.future (H.nonneg hs))))

lemma ratio (hs : 0 ≤ s) : (transport f α e).J s = radialSpeed mass f (α s) := by
  have h := flat_outer (plane_preserved g.run flat (flat_velocity _ _) (g.future (H.nonneg hs)))
  rw [Orbit.J,outer g H hs]
  exact congrArg (· / Detection.rho mass f (α s)) (xy_dot h _)

lemma far (hs : 0 ≤ s) : 500+24/100*p*s ≤ (transport f α e).R s := by
  rw [outer g H hs]
  have ha := g.toTrial.forward H hs
  have hd := g.room (H.nonneg hs)
  unfold BoundedPair.clearance at hd
  have hb := mul_le_mul (Tilt.Kick.fast_pace g.fast) ha (by positivity)
    (by linarith [Tilt.Kick.fast_pace g.fast,g.fast])
  nlinarith [mul_nonneg (show 0 ≤ p by linarith [g.fast]) hs]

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
  rw [Wave.Bridge.area]
  have ht := H.nonneg hs
  rw [Orbit.H,transport,xy_det,g.exterior_area ht]
  change 3/4*(signed f 0-signed f (α s)) = _
  rw [g.toTrial.at_launch]

end Passage

end Tidal.Shooting.Shift

end ThreeBody.Space
