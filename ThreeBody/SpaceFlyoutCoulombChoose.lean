module

public import ThreeBody.SpaceFlyoutCoulombIsolation

/-! # The identity of a relatively small pair eventually stabilizes -/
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

open Detection (rho innerRadius outerRadius)
open Ejection (near_pair)
open BoundedPair (binding binding_pos)


/-- The named edge remains on the small side of its exclusion band. -/
def Core (M : Masses) (f : ℝ → Triple3) :=
  ∀ᶠ t in atTop, lengthAt f t ≤ gap M*radiusAt M f t

include j

lemma persists (hf : Tendsto (score M e f) atTop atTop)
    (h : ∃ᶠ t in atTop, lengthAt f t < gap M * radiusAt M f t) : Core M f := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (j.no_tie hf)
  obtain ⟨s,hs,hs₀,hs'⟩ := (h.and_eventually
    ((eventually_ge_atTop (0:ℝ)).and (eventually_ge_atTop a))).exists
  filter_upwards [eventually_ge_atTop s] with t ht
  by_contra! hgt
  let p : ℝ → ℝ := fun u => lengthAt f u - gap M*radiusAt M f u
  have hc : ContinuousOn p (Icc s t) := by
    intro u hu
    have hh := hs₀.trans hu.1
    exact ((j.length_cont hh).sub
      ((j.radius_rate hh).continuousAt.const_mul (gap M))).continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc ht hc
    (show (0:ℝ) ∈ Icc (p s) (p t) from ⟨sub_nonpos.mpr hs.le,sub_nonneg.mpr hgt.le⟩)
  exact ha u (hs'.trans hu.1) (sub_eq_zero.mp hu')

lemma compacting (hf : Tendsto (score M e f) atTop atTop) (h : Core M f) (hb : 0 < b) :
    ∀ᶠ t in atTop, lengthAt f t < b * radiusAt M f t := by
  filter_upwards [eventually_ge_atTop (0:ℝ),h,j.some_short hf (lt_min hb (gap_pos M))]
    with t ht hl hs
  have hp := j.rad_pos ht
  rcases hs with hr|hs
  · exact hr.trans_le (mul_le_mul_of_nonneg_right (min_le_left b _) hp.le)
  have hh := hs.trans_le (mul_le_mul_of_nonneg_right (min_le_right b _) hp.le)
  have ha := mul_pos (gap_pos M) hp
  linarith only [hh,j.far_sep ht hl,ha]

omit j in
lemma cycle_radius (M : Masses) (f : ℝ → Triple3) :
    radiusAt (Ejection.Cycle.masses M) (Ejection.Cycle.next f) = radiusAt M f := by
  funext t
  simp only [radiusAt,inertiaAt,Ejection.Cycle.next,Ejection.Cycle.spread]

open Ejection.Cycle (masses)

theorem choose (hf : Tendsto (score M e f) atTop atTop) :
    Core M f ∨ Core (masses M) (Ejection.Cycle.next f) ∨
      Core (masses (masses M)) (Ejection.Cycle.next (Ejection.Cycle.next f)) := by
  have hn : ∀ᶠ t in atTop,
      lengthAt f t < gap M*radiusAt M f t ∨
      lengthAt (Ejection.Cycle.next f) t < gap (masses M)*radiusAt M f t ∨
      lengthAt (Ejection.Cycle.next (Ejection.Cycle.next f)) t <
        gap (masses (masses M))*radiusAt M f t := by
    filter_upwards [eventually_ge_atTop (0:ℝ),
      j.some_short hf (lt_min (gap_pos M)
        (lt_min (gap_pos (masses M)) (gap_pos (masses (masses M)))))] with t ht hs
    have hp := (j.rad_pos ht).le
    rw [split_sep,min_lt_iff] at hs
    rcases hs with h₁|h₂|h₃
    · exact Or.inl (h₁.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hp))
    · exact Or.inr (Or.inl (h₂.trans_le (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) hp)))
    exact Or.inr (Or.inr (h₃.trans_le (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hp)))
  rcases frequently_or_distrib.mp hn.frequently with h|h
  · exact Or.inl (j.persists hf h)
  rcases frequently_or_distrib.mp h with h|h
  · exact Or.inr (Or.inl (j.cycle.persists (by rwa [cycle_score]) (by rwa [cycle_radius])))
  exact Or.inr (Or.inr (j.cycle.cycle.persists
    (by rwa [cycle_score,cycle_score]) (by rwa [cycle_radius,cycle_radius])))

end Forward

end Tidal.LongRange

end ThreeBody.Space
