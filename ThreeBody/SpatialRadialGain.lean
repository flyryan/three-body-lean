module

public import ThreeBody.SpatialRadialSafety

/-! # A strict extension of the deadline from any nonradial sample -/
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

/-- A positive kinetic excess at just one regular sample strictly advances
the certified deadline. -/
theorem gain (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (ht : 0 ≤ t) (hc : Clear z t)
    (hp : 0 < excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t)))) :
    ∃ u, t < u ∧ forecast M e ell z t < forecast M e ell z u := by
  have hd := total_rate H hc hl he
  have hne : ∀ᶠ u in 𝓝[>] t, forecast M e ell z u ≠ forecast M e ell z t :=
    (hd.eventually_ne (mul_pos
      (mul_pos (div_pos (sensitivity_pos _) (sq_pos_of_pos hl)) hp)
      ((tick_pos _ _ _).mpr hc)).ne').filter_mono (nhdsGT_le_nhdsNE t)
  obtain ⟨u,hu,hut⟩ := (hne.and (show ∀ᶠ u in 𝓝[>] t, t < u from self_mem_nhdsWithin)).exists
  exact ⟨u,hut,lt_of_le_of_ne (forecast_mono H hl he ht hut.le) hu.symm⟩

/-- Any lower bound proved partway through the flight is legitimate for
the original flight. The earlier segment has a positive minimum size. -/
theorem revised_floor (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (hs : 0 ≤ s) (ht : 0 ≤ T) (hd : T < forecast M e ell z s) :
    ∃ a, 0 < a ∧ Floor M e z T a := by
  obtain ⟨w,hw,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs)
    ((inertia_cont M).comp H.full.cont).continuousOn
  refine ⟨min (inertia M (z w)) (buffer ell (forecast M e ell z s) T),
    lt_min (inertia_pos H w) (buffer_pos hl hd),?_⟩
  intro t hct
  rw [min_eq_left ht,max_eq_right ht] at hct
  have hv : 0 ≤ t := H.increasing.le_iff_le.mp (by rw [clock_zero]; exact hct.1)
  rcases le_total t s with h|h
  · exact (min_le_left _ _).trans (hmin (show t ∈ Icc 0 s from ⟨hv,h⟩))
  exact (min_le_min_right _ (hmin (right_mem_Icc.mpr hs))).trans
    (after H hl he hs h hct.2 le_rfl hd)

theorem beyond (H : Run M e z) (hl : 0 < ell) (he : ell^2 = -2*e)
    (ht : 0 ≤ t) (hc : Clear z t)
    (hp : 0 < excess (inertia M (z t)) (radial (z t)) (M.spread (vel M (z t)))) :
    ∃ S ∈ lifetime M e z, duration ell (inertia M (z 0)) (radial (z 0)) < S := by
  obtain ⟨u,hu,hg⟩ := gain H hl he ht hc hp
  obtain ⟨S,hS,hS'⟩ := exists_between ((comparison H hl he ht).trans_lt hg)
  have hpos := (duration_pos hl (inertia_pos H 0) _).trans hS
  obtain ⟨a,ha,hf⟩ := revised_floor H hl he (ht.trans hu.le) hpos.le hS'
  exact ⟨S,floor_time H ha hf,hS⟩

end RadialTime

end Horizon

end ThreeBody.Space
