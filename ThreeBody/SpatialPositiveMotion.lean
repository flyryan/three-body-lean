module

public import ThreeBody.RadialSeriesImprovement
public import ThreeBody.SpatialRadialClock
public import ThreeBody.SpatialInertiaParabola
public import ThreeBody.SpatialTrap

/-! # Radial comparison on a spatial run with binary collisions -/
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

/-- Nonnegative energy makes the radial pairing nondecreasing in
regularized time, including across the binary contacts. -/
theorem outward (H : Run M e z) (he : 0 ≤ e) (hs : 0 ≤ s) (hst : s ≤ t) :
    radial (z s) ≤ radial (z t) := by
  apply (H.pieces t).compare hs le_rfl hst (radial_continuous.comp H.full.cont).continuousOn
  intro u _ hc
  have h₀ : 0 ≤ M.spread (vel M (z u))/2+e :=
    (he.trans (le_max_left _ _)).trans (slope_bound H hc)
  exact ⟨_,mul_nonneg h₀ (tick_nn _ _ _),radial_rate H hc⟩

theorem growth (H : Run M e z) (he : 0 ≤ e) (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : 0 ≤ radial (z s)) :
    inertia M (z s) ≤ inertia M (z t) := by
  apply (H.pieces t).compare hs le_rfl hst ((inertia_cont M).comp H.full.cont).continuousOn
  intro u hu hc
  exact ⟨_,mul_nonneg (mul_nonneg zero_le_two (hr.trans (outward H he hs hu.1.le)))
    (tick_nn _ _ _),H.inertia_rate hc⟩

theorem fall (H : Run M e z) (he : 0 ≤ e) (hs : 0 ≤ s) (hst : s ≤ t)
    (hr : radial (z t) ≤ 0) : inertia M (z t) ≤ inertia M (z s) := by
  apply neg_le_neg_iff.mp
  apply (H.pieces t).compare hs le_rfl hst
    ((inertia_cont M).comp H.full.cont).neg.continuousOn
  intro u hu hc
  have h₀ := (outward H he (hs.trans hu.1.le) hu.2.le).trans hr
  exact ⟨_,neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos zero_le_two h₀) (tick_nn _ _ _)),(H.inertia_rate hc).neg⟩

theorem inward (H : Run M e z) (he : 0 ≤ e)
    (hb : BddAbove (lifetime M e z)) (hs : 0 ≤ s) : radial (z s) < 0 := by
  by_contra! h
  apply H.no_inertia_floor hb (inertia_pos H s)
  filter_upwards [eventually_ge_atTop s] with t ht
  exact growth H he hs ht h

lemma binding (H : Run M e z) (hc : Clear z t) :
    kappa M ≤ (M.spread (vel M (z t))/2-e) * √(inertia M (z t)) := by
  rw [←(H.valid t).energyOf hc]
  simp only [Masses.energyOf,sub_sub_cancel]
  exact Sundman.minimum M ((H.valid t).ordinary.mpr hc)

end PositiveTime

end Horizon

end ThreeBody.Space
