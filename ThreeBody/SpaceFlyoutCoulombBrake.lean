module

public import ThreeBody.SpaceFlyoutCoulombProjection

/-! # A far body always moves outward and coasts to zero unless it ejects -/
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

namespace Remote
variable (j : Remote M e D f)

include j

lemma derivatives : ∀ᶠ t in atTop, 0 < rho M f t ∧
    HasDerivAt (rho M f) (radialSpeed M f t) t ∧
    HasDerivAt (radialSpeed M f) (radialAccel M f t) t := by
  filter_upwards [j.far,j.near] with t ht hn
  have hr := (Ejection.spectator_diff (j.law.laws _ ht.1) ht.2.1).hasDerivAt
  exact ⟨ht.2.2,Newton.Transport.length_deriv hr ht.2.2,
    j.short.speed_deriv j.law ht.1 hn.2.2.1⟩

lemma braking : ∀ᶠ t in atTop, ∀ u ≥ t, radialSpeed M f u ≤ radialSpeed M f t := by
  obtain ⟨s,hs⟩ := eventually_atTop.1
    (j.derivatives.and (j.radial_law.eventually_lt_const (neg_neg_of_pos (positive_gravity M))))
  filter_upwards [eventually_ge_atTop s] with t ht
  intro v hv
  apply neg_le_neg_iff.mp
  apply increase (p₀:=fun t => -radialSpeed M f t) hv
  intro u hu
  obtain ⟨⟨hp,_,ha⟩,h⟩ := hs u (ht.trans hu.1)
  refine ⟨_,ha.neg,neg_nonneg.mpr ?_⟩
  exact le_of_not_gt fun hc => h.not_ge (mul_pos (sq_pos_of_pos hp) hc).le

lemma outward : ∀ᶠ t in atTop, 0 < radialSpeed M f t := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 j.derivatives
  filter_upwards [j.braking,eventually_ge_atTop s] with t hb ht
  obtain ⟨v,hv,hh⟩ := ((eventually_ge_atTop t).and
    (j.outside.eventually (eventually_gt_atTop (rho M f t)))).exists
  by_contra! h
  apply hh.not_ge
  apply neg_le_neg_iff.mp
  apply increase (p₀:=fun u => -rho M f u) hv
  intro u hu
  exact ⟨_,(hs u (ht.trans hu.1)).2.1.neg,neg_nonneg.mpr ((hb u hu.1).trans h)⟩

lemma linear (ha : 0 < a) (h : ∀ᶠ t in atTop, a ≤ radialSpeed M f t) :
    Ejected D f := by
  obtain ⟨s,hs⟩ := eventually_atTop.1 (j.near.and h)
  refine ⟨max s (2*s),a/2,div_pos ha two_pos,?_,?_⟩
  · exact (Ici_subset_Ici.mpr ((hs s le_rfl).1.1.trans (le_max_left _ _))).trans j.full
  intro t ht
  obtain ⟨ht,h₂⟩ := max_le_iff.mp ht
  let x := distance M (Ejection.scale M e) f
  have hb : x s-a*s ≤ x t-a*t := by
    apply increase (p₀:=fun u => x u-a*u) ht
    intro u hu
    obtain ⟨⟨hp,_,hi,_⟩,hv⟩ := hs u hu.1
    exact ⟨_,(j.short.distance_deriv j.law (j.full hp) hi).sub
      ((hasDerivAt_id' u).const_mul a),sub_nonneg.mpr (by rwa [mul_one])⟩
  have hx : x t + Ejection.scale M e ≤ separation (f t) := Ejection.gap_sep _ _ _
  have hp : 0 < x s := (hs s le_rfl).1.2.2.1
  linarith only [mul_le_mul_of_nonneg_left h₂ ha.le,hx,hb,hp,j.short.pos]

theorem slow (he : ¬ Ejected D f) :
    Tendsto (radialSpeed M f) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => j.outward.mono (fun _ h => ha.trans h),?_⟩
  intro a ha
  obtain ⟨s,hs⟩ := eventually_atTop.1 j.braking
  by_cases h : ∃ u ≥ s, radialSpeed M f u < a
  · obtain ⟨u,hu,hv⟩ := h
    exact (eventually_ge_atTop u).mono fun _ ht => (hs u hu _ ht).trans_lt hv
  push Not at h
  exact (he (j.linear ha (eventually_atTop.2 ⟨s,h⟩))).elim

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space
