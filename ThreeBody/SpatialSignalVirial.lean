module

public import ThreeBody.SpatialSignalOverlap
public import ThreeBody.SpaceFlyoutCoulombVirial

/-! # The virial identity on the ordinary part of any flight -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open Tidal.LongRange (inertiaAt)
variable {M N : Masses} {X Y V W : Triple3} {a : ℕ → Sphere}
  {D F : Set ℝ} {f g : ℝ → Triple3} {x t : ℝ}

open Tidal.LongRange
variable {e e' : ℝ}

lemma change_rate (H : Flight M e D f) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    HasDerivAt (dilationAt M f) (2*e+M.binding (f t)) t := by
  obtain ⟨z,B₀⟩ := H.follows
  have hc := follower_clear B₀ ht ho
  have hx := (Horizon.radial_rate B₀.run hc).comp t
    (B₀.run.inverse_deriv (B₀.lives ht) hc)
  rw [mul_inv_cancel_right₀ ((tick_pos _ _ _).mpr hc).ne'] at hx
  have he : M.spread (vel M (z (inverse M e z t))) = 2*e+2*M.binding (f t) := by
    have hv := ((H.laws t ht).regular ho).1
    unfold Masses.energyOf at hv
    change M.spread (speed M e z t) = _
    rw [B₀.rate _ ht ho,change]
    have hr := shift_spread M (M.center (deriv f t)) (centered M (deriv f t))
    rw [restore] at hr
    linarith only [hv,hr]
  rw [he,show (2*e+2*M.binding (f t))/2+e = 2*e+M.binding (f t) by ring] at hx
  exact hx.congr_of_eventuallyEq (eventually_of_mem (H.isOpen.mem_nhds ht)
    fun _ hu => follower_eq H B₀ hu)

lemma curvature_equal (H : Flight M e D f) (K : Flight N e' F g) (ht : t ∈ D ∩ F)
    (ho : Sundman.ordinary (f t)) (hp : Sundman.ordinary (g t))
    (he : inertiaAt M f =ᶠ[𝓝 t] inertiaAt N g) :
    2*e + M.binding (f t) = 2*e' + N.binding (g t) := by
  have hh : dilationAt M f =ᶠ[𝓝 t] dilationAt N g := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    change inertiaAt M f =ᶠ[𝓝 y] inertiaAt N g at hy
    exact congrArg (· / (2:ℝ)) hy.deriv_eq
  exact (change_rate H ht.1 ho).unique ((change_rate K ht.2 hp).congr_of_eventuallyEq hh)

end ThreeBody.Space.Signal
