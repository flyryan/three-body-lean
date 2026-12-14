module

public import ThreeBody.SpaceFlyoutEquivalence

/-! # A sharp parabolic comparison using positions alone -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

/-- The positive part of x to power 3/2. Zero throughout the region
where the annulus gives no useful control of the outer acceleration. -/
def height (x : ℝ) := x*√x

lemma height_zero (hx : s ≤ 0) : height s = 0 := by
  rw [height,Real.sqrt_eq_zero_of_nonpos hx,mul_zero]

lemma height_nonneg (x : ℝ) : 0 ≤ height x := by
  rcases le_total x 0 with h|h
  · exact (height_zero h).ge
  exact mul_nonneg h (Real.sqrt_nonneg _)

lemma height_positive (hx : 0 < height s) : 0 < s :=
  lt_of_not_ge (fun h => hx.ne' (height_zero h))

lemma height_continuous : Continuous height := continuous_id.mul Real.continuous_sqrt

lemma height_rate {p : ℝ → ℝ} (h : HasDerivAt p v s) (hh : 0 < p s) :
    HasDerivAt (fun t => height (p t)) (3/2*(v*√(p s))) s := by
  have hk := Real.sqrt_pos.mpr hh
  convert! h.mul (h.sqrt hh.ne') using 1
  field_simp
  linarith only [congrArg (fun x : ℝ => v*x) (Real.sq_sqrt hh.le)]

lemma last_interval {p : ℝ → ℝ} (hc : ContinuousOn p (Icc s t)) (hst : s < t)
    (ht : 0 < p t) :
    ∃ u ∈ Ico s t, height (p u) ≤ height (p s) ∧ ∀ w ∈ Ioo u t, 0 < p w := by
  let A := {w | w ∈ Icc s t ∧ p w ≤ 0}
  by_cases ha : A.Nonempty
  · have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.isClosed_le hc (continuousOn_const (c:=0))) (fun _ hw => hw.1)
    obtain ⟨u,hu,hm⟩ := hA.exists_isMaxOn ha (continuousOn_id (s:=A))
    have hlt : u < t := hu.1.2.lt_of_ne (by rintro rfl; exact ht.not_ge hu.2)
    refine ⟨u,⟨hu.1.1,hlt⟩,by rw [height_zero hu.2]; exact height_nonneg _,?_⟩
    intro w hw
    by_contra! hn
    exact hw.1.not_ge (hm (show w ∈ A from ⟨⟨hu.1.1.trans hw.1.le,hw.2.le⟩,hn⟩))
  refine ⟨s,⟨le_rfl,hst⟩,le_rfl,?_⟩
  intro w hw
  exact lt_of_not_ge (fun hn => ha ⟨w,⟨hw.1.le,hw.2.le⟩,hn⟩)

/-- A secant faster than the parabolic law forces a point of positive
outgoing Kepler energy. Smoothness is needed only where p is positive. -/
lemma fast_secant {p q : ℝ → ℝ} (hc : ContinuousOn p (Icc s t)) (hst : s < t)
    (hr : ∀ w ∈ Ioo s t, 0 < p w → HasDerivAt p (q w) w)
    (ha : 0 < a)
    (h : height (p s) + 3/2 * √a * (t-s) < height (p t)) :
    ∃ w ∈ Ioo s t, 0 < p w ∧ 0 < q w ∧ a/p w < q w ^ 2 := by
  have ht : 0 < p t := height_positive (lt_of_le_of_lt (add_nonneg (height_nonneg _)
    (mul_nonneg (by positivity) (sub_nonneg.mpr hst.le))) h)
  obtain ⟨u,hu,h₁,h₂⟩ := last_interval hc hst ht
  obtain ⟨w,hw,he⟩ := exists_hasDerivAt_eq_slope (fun w => height (p w))
    (fun w => 3/2*(q w*√(p w))) hu.2
    (height_continuous.comp_continuousOn (hc.mono (Icc_subset_Icc_left hu.1)))
    (fun w hw => height_rate (hr w ⟨hu.1.trans_lt hw.1,hw.2⟩ (h₂ w hw)) (h₂ w hw))
  have hp := h₂ w hw
  have hz : 3/2*√a < 3/2*(q w*√(p w)) := by
    rw [he,lt_div_iff₀ (sub_pos.mpr hu.2)]
    linarith only [h,h₁,mul_le_mul_of_nonneg_left hu.1 (Real.sqrt_nonneg a)]
  have hi : √a < q w*√(p w) := by linarith only [hz]
  have hg := (Real.sqrt_pos.mpr ha).trans hi
  refine ⟨w,⟨hu.1.trans_lt hw.1,hw.2⟩,hp,pos_of_mul_pos_left hg (Real.sqrt_nonneg _),?_⟩
  rw [div_lt_iff₀ hp]
  have hv := (sq_lt_sq₀ (Real.sqrt_nonneg _) hg.le).mpr hi
  rwa [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hp.le] at hv

end Detection

end Tidal

end ThreeBody.Space
