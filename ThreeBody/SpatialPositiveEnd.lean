module

public import ThreeBody.SpatialPositiveLaws

/-! # An exact decision at the earliest possible triple collision -/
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

lemma position_end (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀) (T : ℝ) :
    Tendsto (position M X V₀ T) (𝓝[<] T) (𝓝 (diag (M.center X + T • M.center V₀))) := by
  have hq := ((radiusIn_end he (strength_pos M hx) T).div_const (√(M.spread X))).smul
    (tendsto_const_nhds (x := centered M X))
  have hc := ((line_deriv (M.center X) (M.center V₀) T).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Iio T))
  rw [zero_div,zero_smul] at hq
  have hh := hq.add hc
  rw [zero_add] at hh
  exact hh

theorem aligned_end (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0) (H : MaximalFlight M X V₀ D f)
    (ha : RadialTime.Aligned M X V₀) :
    Tendsto f (𝓝[<] (firstTime M X V₀)) (𝓝 (diag (M.center X + firstTime M X V₀ • M.center V₀))) := by
  apply (position_end hx he _).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using ((whole he hx ha hd H).2 ht).symm

/-- At zero or positive energy an inward central fall has an infinite
past and a finite future with explicitly determined endpoint. -/
theorem interval (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0) (H : MaximalFlight M X V₀ D f)
    (ha : RadialTime.Aligned M X V₀) :
    D = Iio (firstTime M X V₀) := by
  apply Subset.antisymm _ (whole he hx ha hd H).1
  intro t ht
  have hn := RadialTime.cannot_reach H (aligned_end hx he hd H ha)
  exact lt_of_not_ge fun hg => hn (H.flight.interval.Icc_subset H.flight.origin ht
    ⟨(first_pos hx he hd (inwards hx ha)).le,hg⟩)

/-- The force test decides even the instant when the lower time bound
expires. Purely inward velocity at the initial instant alone is insufficient. -/
theorem attained_iff (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0)
    (hb : 2*M.energyOf X V₀*M.spread X < (M.relative X V₀)^2)
    (H : MaximalFlight M X V₀ D f) :
    firstTime M X V₀ ∉ D ↔ RadialTime.Aligned M X V₀ := by
  constructor
  · intro hn
    apply forced hx he H
    intro S hs
    by_contra! ht
    exact hn (H.flight.interval.Icc_subset H.flight.origin hs ⟨(first_pos hx he hd hb).le,ht.le⟩)
  intro ha
  rw [interval hx he hd H ha]
  exact lt_irrefl _

theorem survives_iff (hx : Sundman.ordinary X) (he : 0 ≤ M.energyOf X V₀)
    (hd : M.relative X V₀ < 0)
    (hb : 2*M.energyOf X V₀*M.spread X < (M.relative X V₀)^2)
    (H : MaximalFlight M X V₀ D f) :
    firstTime M X V₀ ∈ D ↔ ¬ RadialTime.Aligned M X V₀ := by
  rw [← attained_iff hx he hd hb H]
  exact not_not.symm

end PositiveTime

end Horizon

end ThreeBody.Space
