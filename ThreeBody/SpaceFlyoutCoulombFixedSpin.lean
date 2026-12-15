module

public import ThreeBody.SpaceFlyoutCoulombUnbounded
public import ThreeBody.SpaceFlyoutSlopeConserve
public import ThreeBody.SpatialReserve

/-! # Angular momentum at ordinary observations separated by any number of contacts -/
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
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
open Shooting.Inclined (total angular_vector vector_eq)


lemma angular_read (B₀ : Follows M e D f z) (ht : t ∈ D) (ho : Sundman.ordinary (f t))
    (x y : E) : M.angular (f t) (deriv f t) x y = angular (z (inverse M e z t)) x y := by
  have hi := (B₀.run.valid _).angular_eq (follower_clear B₀ ht ho) x y
  change M.angular (place M e z t) (speed M e z t) x y = _ at hi
  rw [←inside (B₀.lives ht),B₀.position ht,B₀.rate t ht ho,change,centered_angular] at hi
  exact hi

lemma constant_angular (H : Flight M e D f) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hs' : s ∈ D) (ht' : t ∈ D) (ho : Sundman.ordinary (f s))
    (ho' : Sundman.ordinary (f t)) : total M (f t) (deriv f t) = total M (f s) (deriv f s) := by
  obtain ⟨z,hz⟩ := H.follows
  have hu (u : ℝ) (hu : 0 ≤ u) (hu' : u ∈ D) : 0 ≤ inverse M e z u := by
    apply hz.run.increasing.le_iff_le.mp
    rwa [clock_zero,hz.run.forth (hz.lives hu')]
  apply vector_eq
  intro x y
  rw [←angular_vector,←angular_vector,angular_read hz ht' ho',angular_read hz hs' ho,
    Horizon.angular_constant hz.run (hu t ht ht'),Horizon.angular_constant hz.run (hu s hs hs')]

theorem fixed (H : Flight M e D f) (hd : Ici 0 ⊆ D) :
    ∃ A : E, ∀ t ≥ 0, Sundman.ordinary (f t) → total M (f t) (deriv f t) = A := by
  have hi := (H.laws 0 H.origin).isolated.filter_mono (nhdsGT_le_nhdsNE 0)
  obtain ⟨s,ho,hs⟩ := (hi.and (eventually_mem_nhdsWithin)).exists
  have hx : 0 ≤ s := (show 0 < s from hs).le
  exact ⟨_,fun t ht ho' => constant_angular H hx ht (hd hx) (hd ht) ho ho'⟩

def outerSpin (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  moment (jacobi M f t) (deriv (jacobi M f) t)

lemma split_spin (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    total M (f t) (deriv f t) = innerMass M • spin (f t) (deriv f t) +
      outerMass M • outerSpin M f t := by
  have hd : deriv (jacobi M f) t = Flyout.offset M (deriv f t) :=
    (Flyout.offset_deriv M (h.regular ho).2.1.hasDerivAt).deriv
  rw [outerSpin,hd]
  rfl

end Drifting

end Tidal.LongRange

end ThreeBody.Space
