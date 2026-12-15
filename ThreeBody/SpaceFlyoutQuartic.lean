module

public import ThreeBody.SpaceFlyoutClose

/-! # An inverse fourth-power approach in every sufficiently late time window -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace BoundedPair
open Detection (outerRadius innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos)
open Ejection (separation jacobi radialSpeed radialAccel weight force Pass Law reserve Journey)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}
/-- The late-passage scale. -/
def passCost (M : Masses) (L v : ℝ) :=
  2*angularCost M L v^2/gm M

lemma passCost_pos (M : Masses) (hL : 0 < L) (hv : 0 < v) : 0 < passCost M L v :=
  div_pos (mul_pos two_pos (sq_pos_of_pos (angularCost_pos M hL hv))) (gm_pos M)

/-- In the zero-spin limit the pair visits an inverse fourth-power
neighborhood of collision in every sufficiently late window. -/
theorem Tail.small_visits (i : Tail M e L D f T v) (H : Flight M e D f)
    (hj : Tendsto (turn f) atTop (𝓝 0)) :
    ∀ᶠ s in atTop, ∃ t ∈ Ioo s (s+window M L),
      lengthAt f t * clearance M L f t^4 ≤ passCost M L v := by
  obtain ⟨J,hJ,h⟩ := i.spin_limit H
  have he := tendsto_nhds_unique hJ hj
  subst J
  filter_upwards [eventually_ge_atTop T,i.close H] with s hs hw
  obtain ⟨t,ht,hh⟩ := hw
  refine ⟨t,ht,?_⟩
  have hp := i.positive (hs.trans ht.1.le)
  have hv := h t (hs.trans ht.1.le)
  rw [zero_sub,norm_neg,le_div_iff₀ (sq_pos_of_pos hp)] at hv
  have hz := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (sq_nonneg _)) hv 2
  rw [passCost,le_div_iff₀ (gm_pos M)]
  linarith only [mul_le_mul_of_nonneg_right hh (pow_nonneg hp.le 4),hz]

/-- A clock-only version. The size bound holds at the exhibited t,
which may be a collision time. -/
def SmallVisits (f : ℝ → Triple3) : Prop :=
  ∃ w C : ℝ, 0 < w ∧ 0 < C ∧
    ∀ᶠ s in atTop, ∃ t ∈ Ioo s (s+w), lengthAt f t * t^4 ≤ C

lemma Tail.quartic (i : Tail M e L D f T v) (H : Flight M e D f)
    (hj : Tendsto (turn f) atTop (𝓝 0)) : SmallVisits f := by
  have hp := div_pos i.pace two_pos
  refine ⟨window M L,passCost M L v/(v/2)^4,window_pos M i.pos,
    div_pos (passCost_pos M i.pos i.pace) (pow_pos hp 4),?_⟩
  filter_upwards [eventually_ge_atTop (max 0 (max T (2*T))),i.small_visits H hj] with s hs hw
  obtain ⟨t,ht,hh⟩ := hw
  obtain ⟨hn,hT,hT'⟩ := (show 0 ≤ t ∧ T ≤ t ∧ 2*T ≤ t by
    simpa only [max_le_iff] using hs.trans ht.1.le)
  have hl : v/2*t ≤ clearance M L f t := by
    unfold clearance
    linarith only [i.grows _ hT,i.far,mul_le_mul_of_nonneg_left hT' i.pace.le]
  refine ⟨t,ht,?_⟩
  have hz : 0 ≤ lengthAt f t := norm_nonneg _
  rw [le_div_iff₀ (pow_pos hp 4)]
  exact le_trans (le_of_eq (by ring : lengthAt f t * t^4 * (v/2)^4 =
    lengthAt f t * (v/2*t)^4)) ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hp.le hn) hl 4) hz).trans hh)

lemma SmallVisits.no_floor (h : SmallVisits f)
    (ha : 0 < a) (hb : ∀ᶠ t in atTop, a ≤ lengthAt f t) : False := by
  obtain ⟨w,C,_,_,hw⟩ := h
  have ht : Tendsto (fun t : ℝ => a*t^4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).const_mul_atTop ha
  obtain ⟨S,hS⟩ := eventually_atTop.1 (hb.and (ht.eventually (eventually_gt_atTop C)))
  obtain ⟨_,hs,t,ht,hh⟩ := ((eventually_ge_atTop S).and hw).exists
  obtain ⟨hl,hg⟩ := hS t (hs.trans ht.1.le)
  exact hg.not_ge ((mul_le_mul_of_nonneg_right hl (by positivity)).trans hh)

end BoundedPair
end Tidal

end ThreeBody.Space
