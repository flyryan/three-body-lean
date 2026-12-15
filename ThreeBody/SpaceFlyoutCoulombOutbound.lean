module

public import ThreeBody.SpaceFlyoutCoulombUnbinding

/-! # A zero-energy escape already bounds the other two bodies -/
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
open RadialPhase (instant outside pairing)
open Flyout (innerMass outerMass inner_pos outer_pos left right left_pos right_pos)
open Detection (positive_gravity)
open Ejection (Ejected)
variable {h u : ℝ}

namespace Channel
variable (j : Channel M e D f)

lemma outer : Tendsto (fun t => t⁻¹ • jacobi M f t) atTop (𝓝 j.W) :=
  RadialPhase.limiting_ray (j.late.mono fun _ ht =>
    (Ejection.spectator_diff (j.law ht) (j.apart ht)).hasDerivAt) j.velocity

lemma drift (hh : j.limit ≤ 0) : j.c ≤ ‖j.W‖ := by
  have he := j.outer.norm.add (j.sublinear hh)
  rw [add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [j.late] with t ht
  rw [norm_smul_of_nonneg (inv_pos.mpr (j.pos ht)).le,inv_mul_eq_div,←add_div]
  apply (le_div_iff₀ (j.pos ht)).mpr
  apply (j.sep t ht).trans
  have h := (abs_le.mp (Ejection.near_pair M (f t))).2
  exact (sub_le_iff_le_add'.mp h)

lemma deficit (he : e ≤ 0) : j.limit < 0 := by
  by_contra! hn
  have hh : j.limit ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (he.trans
        (mul_nonneg (outer_pos M).le (div_nonneg (sq_nonneg _) two_pos.le)))) (inner_pos M).le
  have hw : 0 < ‖j.W‖ := j.hc.trans_le (j.drift hh)
  exact (div_neg_of_neg_of_pos (sub_neg.mpr
    (he.trans_lt (mul_pos (outer_pos M) (div_pos (sq_pos_of_pos hw) two_pos)))) (inner_pos M)).not_ge hn

include j in
lemma disperses (hh : ¬ Outcome D f) : Tendsto (lengthAt f) atTop atTop :=
  j.leaves (le_of_not_gt (mt j.stays hh))

end Channel

theorem nonpositive_iff (H : Flight M e D f) (he : e ≤ 0) :
    Ejected D f ↔ Outcome D f := by
  refine ⟨fun h => ?_,And.left⟩
  obtain ⟨j⟩ := channel H h
  exact j.stays (j.deficit he)

theorem unbound (H : Flight M e D f) (h : Ejected D f) (hn : ¬ Outcome D f) :
    0 < e ∧ Tendsto (lengthAt f) atTop atTop ∧
    ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  obtain ⟨j⟩ := channel H h
  have hh := j.disperses hn
  exact ⟨lt_of_not_ge fun he => hn ((nonpositive_iff H he).mp h),hh,
    (j.late.and (hh.eventually (eventually_gt_atTop 0))).mono fun _ ht =>
      j.ordinary ht.1 ht.2⟩

theorem contacts_bounded (H : Flight M e D f) (h : Ejected D f) (hc : Contacts f) :
    Outcome D f := by
  by_contra hn
  exact hc.excludes ((unbound H h hn).2.1.eventually (eventually_gt_atTop _))

end Tidal.LongRange

end ThreeBody.Space
