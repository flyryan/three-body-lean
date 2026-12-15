module

public import ThreeBody.SpaceFlyoutWaveMotion

/-! # Reduction of the tuned launch, with uniform numerical allowances -/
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
open Tilt

lemma xy_axis : xy axis = (3 + 4*Complex.I)/5 := by
  apply Complex.ext <;> norm_num [xy,axis,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem exists_outgoing (h : Slow.selects p k) : ∃ o : Orbit, o.Outgoing p k := by
  obtain ⟨D,f,g⟩ := h
  obtain ⟨α,H⟩ := (Slow.of_chosen g).exists_ray
  refine ⟨transport f α g.leg.e,?_,?_,?_,?_,g.fast,g.tiny_k,fun _ hs => Bridge.law g H hs,
    fun _ hs => g.near_energy (H.nonneg hs),?_,fun _ hs => Bridge.balance g H hs,
    fun _ hs => Bridge.far g H hs,?_,?_⟩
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
  · intro u hu
    rw [Bridge.area,←g.spin_norm (H.nonneg hu)]
    exact g.tiny_spin (H.nonneg hu)
  · intro u hu
    rw [Bridge.ratio g H hu]
    exact g.out_close (H.nonneg hu)
  · have hm := ((proj_cont 2).tendsto 0).comp (g.limit.comp H.future)
    have he : (transport f α g.leg.e).j = fun t => signed f (α t) := funext fun _ => Bridge.area
    rw [he]
    exact hm

end Tidal.Shooting.Wave

end ThreeBody.Space
