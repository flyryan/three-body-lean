module

public import ThreeBody.FlyFar

/-! # The third body retains enough outward velocity to continue escaping -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z : ℝ → Phase}
namespace Run
variable (H : Run z T)
include H

lemma dheight (ht : t ∈ Icc 0 T) :
    HasDerivAt (height ∘ z) (length (z t) * drift (z t)) t := by
  have h := imag_deriv (H.dy ht)
  rw [Complex.real_smul,Complex.im_ofReal_mul] at h
  exact h

lemma ddrift (ht : t ∈ Icc 0 T) :
    HasDerivAt (drift ∘ z) (length (z t) * (gravity (z t)).im) t := by
  have h := imag_deriv (H.dv ht)
  rw [Complex.real_smul,Complex.im_ofReal_mul] at h
  exact h

lemma rises (ht : t ∈ Icc 0 T) (h : ∀ r ∈ Icc 0 t, loose (z r)) :
    height (z 0) ≤ height (z t) := by
  apply increasing (f := height ∘ z) (g := fun s => length (z s) * drift (z s))
    (fun _ hi => H.dheight (Icc_subset_Icc_right ht.2 hi)) _ ht.1
  exact fun _ hi => mul_nonneg (length_nn _) (le_trans (by norm_num) (h _ hi).1)

lemma clears (ht : t ∈ Icc 0 T) (h : ∀ r ∈ Icc 0 t, loose (z r))
    (hx : 10000 ≤ height (z 0)) : high (z t) :=
  ⟨hx.trans (H.rises ht h),(h _ (right_mem_Icc.mpr ht.1)).2⟩

lemma saved (ht : t ∈ Icc 0 T) (hp : high (z t)) (hl : loose (z t)) :
    ∃ d, HasDerivAt (fun u => drift (z u) - 60 / height (z u)) d t ∧ 0 ≤ d := by
  have hh : 0 < height (z t) := by linarith only [hp.1]
  refine ⟨_,(H.ddrift ht).sub ((hasDerivAt_const t (60:ℝ)).div (H.dheight ht) hh.ne'),?_⟩
  have hv := ((neg_le_abs (gravity (z t)).im).trans
    (Complex.abs_im_le_norm _)).trans (forces_far hp).2
  have hy := hl.1
  have hq := length_nn (z t)
  suffices hg : 0 ≤ (gravity (z t)).im * height (z t)^2 + 60 * drift (z t) by
    field_simp
    linarith only [mul_nonneg hq hg]
  rw [le_div_iff₀ (sq_pos_of_pos hh)] at hv
  linarith only [hv,hy]

lemma faster (ht : t ∈ Icc 0 T) (h : ∀ r ∈ Icc 0 t, loose (z r))
    (hx : 10000 ≤ height (z 0)) (hv : 1/4 < drift (z 0)) : 1/5 < drift (z t) := by
  have hh : drift (z 0) - 60 / height (z 0) ≤ drift (z t) - 60 / height (z t) := by
    apply Escape.increasing (f := fun u => drift (z u) - 60 / height (z u)) ht.1
    intro r hr
    have hi := Icc_subset_Icc_right ht.2 hr
    exact H.saved hi (H.clears hi (fun _ hu => h _ (Icc_subset_Icc_right hr.2 hu)) hx) (h _ hr)
  have ha : 60 / height (z 0) ≤ 60/10000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have hb : 0 < height (z t) := lt_of_lt_of_le (by norm_num) (hx.trans (H.rises ht h))
  linarith only [ha,hv,hh,show 0 < 60 / height (z t) by positivity]

end Run

end ThreeBody.Release.Escape.Lift
