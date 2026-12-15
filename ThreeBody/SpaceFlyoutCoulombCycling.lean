module

public import ThreeBody.SpaceFlyoutCoulombEscapeFromHits

/-! # Rotation of labels preserves maximal motion and its clock -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection.Cycle (labels masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}
open Ejection
open Enclosures hiding Point point
variable {p : Problem}

theorem Forward.cycle (j : Forward M e D f) :
    Forward (masses M) e D (Ejection.Cycle.next f) :=
  ⟨Ejection.Cycle.journey_next j.law,j.full,j.energy⟩

lemma cycle_momentum (M : Masses) (Q V : Triple3) (x y : E) :
    (masses M).angular (labels Q) (labels V) x y = M.angular Q V x y := by
  simp only [Masses.angular,Masses.relative,components,labels,Ejection.Cycle.total,Real.inner_apply]
  unfold masses
  ring

theorem cycle_maximal (H : MaximalFlight M Q V D f) :
    MaximalFlight (masses M) (labels Q) (labels V) D (Ejection.Cycle.next f) := by
  refine ⟨?_,congrArg labels H.position,Ejection.Cycle.deriv_labels H.velocity,?_,?_,?_,?_⟩
  · rw [Ejection.Cycle.energy]
    exact Ejection.Cycle.flight H.flight
  · intro s hs t ht
    simpa only [Ejection.Cycle.next,Ejection.Cycle.ordinary] using H.finite _ hs _ ht
  · rw [Ejection.Cycle.center,Ejection.Cycle.center]
    exact ⟨fun hb => (Ejection.Cycle.cont.tendsto _).comp (H.ends.1 hb),
      fun hb => (Ejection.Cycle.cont.tendsto _).comp (H.ends.2 hb)⟩
  · intro x y hx
    rw [cycle_momentum] at hx
    exact H.all _ _ hx
  · intro h U g hg hg₀ hg'
    have k := H.longest h U (Ejection.Cycle.next (Ejection.Cycle.next g))
      (Ejection.Cycle.flight (Ejection.Cycle.flight hg)) (congrArg labels (congrArg labels hg₀))
      (Ejection.Cycle.deriv_labels (Ejection.Cycle.deriv_labels hg'))
    exact ⟨k.1,fun _ ha => congrArg labels (k.2 ha)⟩

lemma cycle_score (M : Masses) (e : ℝ) (f : ℝ → Triple3) :
    Forward.score (masses M) e (Ejection.Cycle.next f) = Forward.score M e f := by
  have h : inertiaAt (masses M) (Ejection.Cycle.next f) = inertiaAt M f :=
    funext fun _ => Ejection.Cycle.spread M _
  funext t
  simp only [Forward.score,radiusAt,dilationAt,h]

end Tidal.LongRange

end ThreeBody.Space
