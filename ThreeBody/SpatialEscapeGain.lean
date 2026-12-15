module

public import ThreeBody.SpatialEscapeBorder

/-! # A positive gain even at zero surplus -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Endpoint
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R α β l m h γ : ℝ} {n i : ℕ}

open Flyout (left right left_pos right_pos outerMass outer_pos)
open Detection (rho innerRadius outerRadius positive_gravity)
open Ejection (separation radialSpeed radialAccel jacobi force Journey)


structure Gain (M : Masses) (D : Set ℝ) (f : ℝ → Triple3) (T L v : ℝ) : Prop where
  full : Ici T ⊆ D
  speed : 0 < v
  better : score M L f T < v^2
  pair : ∀ t ≥ T, innerRadius (f t) < L
  pace : ∀ t ≥ T, v < radialSpeed M f t
  away : ∀ t ≥ T, rho M f T + v*(t-T) ≤ rho M f t
  apart : ∀ t ≥ T, rho M f T-heavy M*L+v*(t-T) ≤ separation (f t)

/-- The terminal speed bound improves strictly, even if the initial
squared-speed surplus vanishes. No effective size of this improvement
is presumed. -/
theorem Border.gain (i : Border M e L f T) (H : Journey M e D f) (ht : T ∈ D) :
    ∃ v, Gain M D f T L v := by
  have hq : √(score M L f T) < radialSpeed M f T := by
    rw [Real.sqrt_lt i.fast i.out.le]
    exact sub_lt_self _ (mul_pos (mul_pos two_pos (positive_gravity M))
      (positive i.band.nonneg i.outside))
  obtain ⟨u,hu,hu'⟩ := exists_between hq
  have hx := (i.band.speed_rate H.toFlight ht).continuousAt
  obtain ⟨S,hS,hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (((hx.eventually (lt_mem_nhds hu')).filter_mono nhdsWithin_le_nhds).and
      (i.restart H.toFlight ht))
  obtain ⟨_,hd,hc,hk⟩ := hb (right_mem_Ioc.mpr hS)
  obtain ⟨w,hw,hw'⟩ := hc.exit H hd
  let v := min u w
  have hv : √(score M L f T) < v := lt_min hu ((Real.sqrt_lt i.fast hw'.speed.le).mpr (hw.symm ▸ hk))
  have hv' := (Real.sqrt_nonneg _).trans_lt hv
  have speed (t : ℝ) (h : T ≤ t) : v < radialSpeed M f t := by
    rcases le_total S t with h₁|h₁
    · exact (min_le_right _ _).trans_lt (hw'.pace t h₁)
    exact (min_le_left _ _).trans_lt (h.eq_or_lt.elim (fun e => e ▸ hu')
      (fun he => (hb ⟨he,h₁⟩).1))
  have frame (t : ℝ) (h : T ≤ t) :
      t ∈ D ∧ innerRadius (f t) < L ∧ Band M L (f t) := by
    rcases h.eq_or_lt with h'|h'
    · subst t
      exact ⟨ht,i.inside,i.band⟩
    obtain ⟨hd,hb,hr,_⟩ := i.later H ht h'
    exact ⟨hd,hb,hb.le,i.outside.trans hr⟩
  have step (t : ℝ) (h : T ≤ t) : rho M f T + v*(t-T) ≤ rho M f t := by
    have hh := increase (p₀:=fun s => rho M f s - v*s) h fun s hs => by
      obtain ⟨hd,_,hi⟩ := frame s hs.1
      refine ⟨_,(hi.distance_rate (H.laws s hd)).sub ((hasDerivAt_id' s).const_mul v),?_⟩
      rw [mul_one]
      exact sub_nonneg.mpr (speed s hs.1).le
    linarith only [hh]
  refine ⟨v,fun t h => (frame t h).1,hv',(Real.sqrt_lt i.fast hv'.le).mp hv,
    fun t h => (frame t h).2.1,speed,step,?_⟩
  intro t h
  have hh : rho M f t-heavy M*L ≤ separation (f t) := (frame t h).2.2.clear
  linarith only [step t h,hh]

end Tidal.Endpoint

end ThreeBody.Space
