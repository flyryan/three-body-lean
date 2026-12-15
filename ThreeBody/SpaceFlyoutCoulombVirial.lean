module

public import ThreeBody.SpaceFlyoutCoulombContinuity

/-! # An intrinsic expanding coordinate and the physical virial identities -/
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

namespace Forward
variable (j : Forward M e D f)

include j

lemma here (ht : 0 ≤ t) : t ∈ D := j.full ht
lemma physical (ht : 0 ≤ t) : Physical M e f t := j.law.laws _ (j.here ht)
lemma pos (ht : 0 ≤ t) : 0 < inertiaAt M f t := (j.physical ht).apart
lemma size_rate (ht : 0 ≤ t) :
    HasDerivAt (inertiaAt M f) (2*dilationAt M f t) t :=
  (dilated j.law.toFlight (j.here ht)).1
lemma rad_pos (ht : 0 ≤ t) : 0 < radiusAt M f t := Real.sqrt_pos.mpr (j.pos ht)
lemma rad_sq (ht : 0 ≤ t) : radiusAt M f t ^ 2 = inertiaAt M f t :=
  Real.sq_sqrt (j.pos ht).le
lemma radius_rate (ht : 0 ≤ t) :
    HasDerivAt (radiusAt M f) (dilationAt M f t/radiusAt M f t) t := by
  convert! (j.size_rate ht).sqrt (j.pos ht).ne' using 1
  unfold radiusAt
  ring
lemma dil_cont (ht : 0 ≤ t) : ContinuousAt (dilationAt M f) t :=
  (dilated j.law.toFlight (j.here ht)).2
lemma read (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    dilationAt M f t = M.relative (f t) (deriv f t) :=
  dilation_eq j.law.toFlight (j.here ht) ho
lemma kinetic (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    M.spread (deriv f t) = 2*e + 2*M.binding (f t) := by
  have he := ((j.physical ht).regular ho).1
  unfold Masses.energyOf at he
  linarith only [he]

lemma dil_rate (ht : 0 ≤ t) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (dilationAt M f) (2*e+M.binding (f t)) t := by
  obtain ⟨z,B₀⟩ := j.law.toFlight.follows
  have hc := follower_clear B₀ (j.here ht) ho
  have hx := (Horizon.radial_rate B₀.run hc).comp t
    (B₀.run.inverse_deriv (B₀.lives (j.here ht)) hc)
  rw [mul_inv_cancel_right₀ ((tick_pos _ _ _).mpr hc).ne'] at hx
  have he : M.spread (vel M (z (inverse M e z t))) = 2*e+2*M.binding (f t) := by
    change M.spread (speed M e z t) = _
    rw [B₀.rate _ (j.here ht) ho,change,←j.kinetic ht ho]
    simpa only [restore] using
      (shift_spread M (M.center (deriv f t)) (centered M (deriv f t))).symm
  rw [he,show (2*e+2*M.binding (f t))/2+e = 2*e+M.binding (f t) by ring] at hx
  exact hx.congr_of_eventuallyEq (eventually_of_mem (j.law.isOpen.mem_nhds (j.here ht))
    fun _ hu => follower_eq j.law.toFlight B₀ hu)

lemma pieces (t : ℝ) : Sundman.Pieces t (fun u => Sundman.ordinary (f u)) := by
  intro u hu
  have h := ((j.physical hu.1).isolated).filter_mono (nhdsGT_le_nhdsNE u)
  exact mem_nhdsGT_iff_exists_Ioo_subset.mp h

lemma compare {p : ℝ → ℝ} (hs : 0 ≤ s) (ht : s ≤ t)
    (hc : ∀ u ∈ Icc s t, ContinuousAt p u)
    (hd : ∀ u ∈ Ioo s t, Sundman.ordinary (f u) → ∃ d ≥ 0, HasDerivAt p d u) :
    p s ≤ p t :=
  (j.pieces t).compare hs le_rfl ht (fun _ hu => (hc _ hu).continuousWithinAt) hd

end Forward

end Tidal.LongRange

end ThreeBody.Space
