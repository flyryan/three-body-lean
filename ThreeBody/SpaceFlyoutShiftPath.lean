module

public import ThreeBody.SpaceFlyoutShiftBridge

/-! # The scaled orbit with a free limiting angular momentum -/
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
structure OpenPath (o : Orbit) (p k : ℝ) : Prop where
  launch_x : o.x 0 = 1
  launch_u : o.u 0 = Complex.I*k
  launch_y : o.y 0 = 300+400*Complex.I
  launch_v : o.v 0 = p*((3+4*Complex.I)/5)
  speed : 1 ≤ p
  narrow : |k| ≤ 1/100000
  law : ∀ s ≥ 0, o.Law s
  negative : ∀ s ≥ 0, |o.h s + 2| ≤ 1/200000
  angular : ∀ s ≥ 0, |o.j s| ≤ 3/200000
  change : ∀ s ≥ 0, |k-o.j s| ≤ 1/200000
  balance : ∀ s ≥ 0, o.H s = 3/4*(k-o.j s)
  escape : ∀ s ≥ 0, 500+24/100*p*s ≤ o.R s
  rate : ∀ s ≥ 0, 99/100*p ≤ o.J s ∧ o.J s ≤ 71/70*p
  final : Tendsto o.j atTop (𝓝 (target p k))

open Tilt

theorem Arc.path (g : Arc p k D f) : ∃ o : Orbit, OpenPath o p k := by
  obtain ⟨α,H⟩ := g.toTrial.exists_ray
  refine ⟨transport f α g.leg.e,?_,?_,?_,?_,g.fast,g.narrow,fun _ hs => Passage.law g H hs,
    fun _ hs => g.near_energy (H.nonneg hs),?_,?_,fun _ hs => Passage.balance g H hs,
    fun _ hs => Passage.far g H hs,?_,?_⟩
  · change xy (pair (f (α 0))) = _
    rw [H.start,g.run.position,initial_pair]
    apply Complex.ext <;> norm_num [xy,base]
  · change xy (pair (deriv f (α 0))) = _
    rw [H.start,g.run.velocity.deriv,velocity_pair,xy_smul]
    apply Complex.ext <;> simp [xy,normal]
  · change xy (Flyout.offset mass (f (α 0))) = _
    rw [H.start,g.run.position,initial_offset,xy_smul,xy_axis]
    push_cast
    ring
  · change xy (deriv (jacobi mass f) (α 0)) = _
    rw [H.start,g.start_speed,xy_smul,xy_axis]
  · intro u hu; rw [Wave.Bridge.area]; exact g.size (H.nonneg hu)
  · intro u hu; rw [Wave.Bridge.area]; exact g.change (H.nonneg hu)
  · intro u hu; rw [Passage.ratio g H hu]; exact g.speed_bounds (H.nonneg hu)
  · have he : (transport f α g.leg.e).j = fun t => signed f (α t) := funext fun _ => Wave.Bridge.area
    rw [he]
    exact g.toTrial.signed_limit.comp H.future

end Tidal.Shooting.Shift

end ThreeBody.Space
