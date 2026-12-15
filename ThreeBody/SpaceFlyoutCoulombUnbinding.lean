module

public import ThreeBody.SpaceFlyoutCoulombPressure
public import ThreeBody.SpaceFlyoutShootBarrier

/-! # Sharp separation of bounded and dispersive channels -/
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

lemma separated {t : ℝ} (hp : 0 < pairing f t) : 0 < lengthAt f t := by
  rcases (show 0 ≤ lengthAt f t from norm_nonneg _).eq_or_lt with h|h
  · exact False.elim (hp.ne (RadialPhase.pairing_zero h.symm).symm)
  exact h

lemma expansion (hh : 0 ≤ j.limit) :
    ∃ v > 0, ∀ᶠ t in atTop, v ≤ pairing f t := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((eventually_gt_atTop j.T).and (j.virial_pos hh))
  obtain ⟨t,ht,hp⟩ := ((j.sometimes hh).and_eventually (eventually_ge_atTop T)).exists
  refine ⟨pairing f t,ht,?_⟩
  filter_upwards [eventually_ge_atTop t] with s hs
  obtain ⟨u,hu,hg⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs)
    (show ContinuousOn (pairing f) (Icc t s)
      from fun z hz => (j.dil_cont (hT z (hp.trans hz.1)).1).continuousWithinAt)
  have hp' : pairing f t ≤ pairing f u := hg (left_mem_Icc.mpr hs)
  by_contra! hn
  have hus : u < s := hu.2.lt_of_ne (fun h => hn.not_ge (h ▸ hp'))
  have hr := separated (ht.trans_le hp')
  obtain ⟨d,hd,hk⟩ := (hT u (hp.trans hu.1)).2 hr
  have hpos := pos_of_mul_pos_right ((div_pos (gm_pos M) two_pos).trans_le hk) hr.le
  obtain ⟨w,hw,hw'⟩ := Shooting.Tilt.rises hd hpos hus
  exact hw'.not_ge (hg (show w ∈ Icc t s from ⟨hu.1.trans hw.1.le,hw.2.le⟩))

lemma leaves (hh : 0 ≤ j.limit) : Tendsto (lengthAt f) atTop atTop := by
  obtain ⟨v,hv,h⟩ := j.expansion hh
  have hz : Tendsto (fun t => lengthAt f t ^ 2) atTop atTop := by
    apply Detection.grows (mul_pos two_pos hv)
    filter_upwards [eventually_gt_atTop j.T,h] with t ht hp
    exact ⟨_,j.squared ht,mul_le_mul_of_nonneg_left hp two_pos.le⟩
  exact tendsto_atTop.2 fun b => by
    filter_upwards [hz.eventually (eventually_ge_atTop (b^2))] with t ht
    exact le_of_sq_le_sq ht (norm_nonneg _)

lemma stays (hh : j.limit < 0) : Outcome D f := by
  have hn : j.limit < j.limit/2 := by linarith only [hh]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (j.late.and (j.energy.eventually_lt_const hn))
  have hp : 0 < -j.limit := neg_pos.mpr hh
  refine ⟨j.escapes,T,2*gm M/(-j.limit),div_pos (mul_pos two_pos (gm_pos M)) hp,?_⟩
  intro t ht
  obtain ⟨ht',hh'⟩ := hT t ht
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  apply (le_div_iff₀ hp).mpr
  change lengthAt f t * _ ≤ _
  linarith only [(mul_nonneg hr (sq_nonneg _)).trans (j.weighted ht'),
    mul_le_mul_of_nonneg_right hh'.le hr]

theorem bounded_iff : Outcome D f ↔ j.limit < 0 := by
  refine ⟨fun h => ?_,j.stays⟩
  by_contra! hn
  obtain ⟨T,B,_,hb⟩ := h.2
  obtain ⟨t,ht,hr⟩ := ((eventually_ge_atTop T).and
    ((j.leaves hn).eventually (eventually_gt_atTop B))).exists
  exact hr.not_ge (hb t ht)

theorem recedes_iff : Tendsto (lengthAt f) atTop atTop ↔ 0 ≤ j.limit := by
  refine ⟨fun h => ?_,j.leaves⟩
  by_contra! hn
  obtain ⟨T,B,_,hb⟩ := (j.stays hn).2
  obtain ⟨t,ht,hr⟩ := ((eventually_ge_atTop T).and (h.eventually (eventually_gt_atTop B))).exists
  exact hr.not_ge (hb t ht)

end Channel

end Tidal.LongRange

end ThreeBody.Space
