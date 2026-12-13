module

public import ThreeBody.SpatialPositiveReserve

/-! # A test that guarantees the entire forward trajectory -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

namespace PositiveTime
open ThreeBody.Sundman.RadialSeries
open ThreeBody.Sundman (kappa kappa_pos)

variable {I J : ℝ} {n : ℕ} {X V₀ : Triple3} {D : Set ℝ} {f : ℝ → Triple3}

/-- A strict shortfall in the initial inward speed protects the
trajectory for all future time. The estimate continues through turns. -/
theorem protected_size (H : Run M e z) (he : 0 ≤ e) (ht : 0 ≤ t)
    (hb : (min 0 (radial (z 0)))^2 < b) (hg : b ≤ guard e (kappa M) (inertia M (z 0))) :
    reserve (inertia M (z 0)) (min 0 (radial (z 0))) b ≤ inertia M (z t) := by
  have hi := inertia_pos H 0
  apply RadialTime.prevent_dip H ht le_rfl (reserve_le hi hb)
  intro u hu hr
  have h₀ := (outward H he le_rfl hu.1).trans hr
  rw [min_eq_right h₀] at hb ⊢
  refine reserve_bound he (kappa_pos M) (inertia_pos H u)
    (fall H he le_rfl hu.1 hr) hb hg ?_
  exact (improving H he le_rfl le_rfl hu.1 hr).trans (sub_le_self _ (sq_nonneg _))

theorem unbounded (H : Run M e z) (he : 0 ≤ e)
    (hb : (min 0 (radial (z 0)))^2 < b) (hg : b ≤ guard e (kappa M) (inertia M (z 0))) :
    ¬ BddAbove (lifetime M e z) := by
  intro h
  apply H.no_inertia_floor h (reserve_pos (inertia_pos H 0) hb)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact protected_size H he ht hb hg

/-- A nonnegative energy run that is finite in future time has the
necessary inward speed at every nonnegative regularized time. -/
theorem sufficient_speed (H : Run M e z) (he : 0 ≤ e)
    (hb : BddAbove (lifetime M e z)) (hs : 0 ≤ s) :
    guard e (kappa M) (inertia M (z s)) ≤ radial (z s)^2 := by
  by_contra! h
  apply H.no_inertia_floor hb (reserve_pos (inertia_pos H s) h)
  filter_upwards [eventually_ge_atTop s] with t ht
  have hr := (inward H he hb (hs.trans ht)).le
  refine reserve_bound he (kappa_pos M) (inertia_pos H t)
    (fall H he hs ht hr) h le_rfl ?_
  exact (improving H he le_rfl hs ht hr).trans (sub_le_self _ (sq_nonneg _))

end PositiveTime

end Horizon

end ThreeBody.Space
