module

public import ThreeBody.SpatialRadialDuration

/-! # A lower estimate of the collapse time that can only increase -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

def forecast (M : Masses) (e ell : ℝ) (z : ℝ → Phase) (t : ℝ) :=
  clock M e z t + duration ell (inertia M (z t)) (radial (z t))

lemma forecast_cont (H : Run M e z) (ell : ℝ) : Continuous (forecast M e ell z) := by
  have hc : Continuous shape := continuous_iff_continuousAt.mpr
    (fun y => (shape_deriv y).continuousAt)
  exact H.clock_cont.add ((((inertia_cont M).comp H.full.cont).sqrt.div_const ell).mul
    (hc.comp ((speed_cont H).div_const ell)))

/-- No radial comparison deadline is lost, even across a binary contact. -/
theorem forecast_mono (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (hs : 0 ≤ s) (ht : s ≤ t) :
    forecast M e ell z s ≤ forecast M e ell z t := by
  apply (H.pieces t).compare hs le_rfl ht (forecast_cont H ell).continuousOn
  intro u hu hc
  refine ⟨_,?_,total_rate H hc hl he⟩
  exact mul_nonneg
    (mul_nonneg (div_nonneg (sensitivity_pos _).le (sq_nonneg _))
      (excess_nonneg H (hs.trans hu.1.le) hc)) (tick_nn _ _ _)

theorem comparison (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e) (ht : 0 ≤ t) :
    duration ell (inertia M (z 0)) (radial (z 0)) ≤ forecast M e ell z t := by
  simpa only [forecast,clock_zero,zero_add] using forecast_mono H hl he le_rfl ht

/-- If a certain size is impossible on inward motion or at rest, a flight
that started above it cannot dip below, even at a binary contact. -/
theorem prevent_dip (H : Run M e z) (hst : s ≤ t) (hs : 0 ≤ s)
    (ha : a ≤ inertia M (z s))
    (h : ∀ u ∈ Icc s t, radial (z u) ≤ 0 → a ≤ inertia M (z u)) :
    a ≤ inertia M (z t) := by
  by_contra! ht
  obtain ⟨d,hd,hd'⟩ := exists_between ht
  obtain ⟨v,hv,hv',hu⟩ := last_visit ((inertia_cont M).comp H.full.cont) hst hd.le
  have h₀ : d ≤ inertia M (z v) := by
    rcases hv' with rfl|hv'
    · exact hd'.le.trans ha
    exact hv'.ge
  refine hd.not_ge (h₀.trans ?_)
  apply (H.pieces t).compare (hs.trans hv.1) le_rfl hv.2
    ((inertia_cont M).comp H.full.cont).continuousOn
  intro u h' hc
  refine ⟨_,?_,H.inertia_rate hc⟩
  have hr : 0 < radial (z u) := by
    by_contra! hr
    exact hd'.not_ge ((h u ⟨hv.1.trans h'.1.le,h'.2.le⟩ hr).trans (hu u (Ioo_subset_Icc_self h')))
  exact mul_nonneg (mul_nonneg zero_le_two hr.le) (tick_nn _ _ _)

end RadialTime

end Horizon

end ThreeBody.Space
