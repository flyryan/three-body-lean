module

public import ThreeBody.SpatialWindowIdentify
public import ThreeBody.SpatialRayShift

/-! # The size, slope and curvature at an ordinary launch -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Measurement
namespace Sharp

/-- A function, its derivative near zero and the rate of change of that
derivative at zero. No high order analyticity is needed here. -/
structure Curve (p v : ℝ → ℝ) (a b c : ℝ) : Prop where
  start : p 0=a
  slope : v 0=b
  acceleration : HasDerivAt v c 0
  near : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt p (v s) s

lemma Curve.gap {p v q w : ℝ → ℝ} {a b c r u z : ℝ}
    (x : Curve p v a b c) (y : Curve q w r u z) :
    Curve (fun s => p s-q s) (fun s => v s-w s) (a-r) (b-u) (c-z) := by
  refine ⟨by rw [x.start,y.start],by rw [x.slope,y.slope],x.acceleration.fun_sub y.acceleration,?_⟩
  filter_upwards [x.near,y.near] with s hs ht
  exact hs.fun_sub ht

/-- The ordinary launch gives a genuine second derivative without any
assumption on the sign of the energy or the later outcome. -/
theorem curvature (H : MaximalFlight M Q V D f) :
    Curve (inertiaAt M f) (fun s => 2*dilationAt M f s)
      (M.spread Q) (2*M.relative Q V) (2*(M.spread V-M.binding Q)) := by
  have hr := regular_launch H
  have ho : Sundman.ordinary (f 0) := H.position.symm ▸ hr
  have ht := H.flight.origin
  refine ⟨by rw [inertiaAt,H.position],?_,?_,?_⟩
  · rw [dilation_eq H.flight ht ho,H.position,H.velocity.deriv]
  · obtain ⟨z,B₀⟩ := H.flight.follows
    have hc := follower_clear B₀ ht ho
    have hx := (Horizon.radial_rate B₀.run hc).comp 0
      (B₀.run.inverse_deriv (B₀.lives ht) hc)
    rw [mul_inv_cancel_right₀ ((tick_pos _ _ _).mpr hc).ne'] at hx
    have he : M.spread (vel M (z (inverse M (M.energyOf Q V) z 0))) = M.spread V := by
      change M.spread (speed M (M.energyOf Q V) z 0) = _
      rw [B₀.rate _ ht ho,change,H.velocity.deriv]
      simpa only [restore] using (shift_spread M (M.center V) (Space.centered M V)).symm
    rw [he,show M.spread V/2+M.energyOf Q V=M.spread V-M.binding Q by
      rw [Masses.energyOf];ring] at hx
    exact (hx.congr_of_eventuallyEq (eventually_of_mem (H.flight.isOpen.mem_nhds ht)
      (fun _ hu => follower_eq H.flight B₀ hu))).const_mul 2
  filter_upwards [H.flight.isOpen.mem_nhds ht] with s hs
  exact (dilated H.flight hs).1

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
