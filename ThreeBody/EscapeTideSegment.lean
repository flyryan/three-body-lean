module

public import ThreeBody.EscapeTideDiff

/-! # Segment estimates above a fixed physical height -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {x y x' y' z w d : ℂ} {R B t : ℝ}

namespace Tide

def line (z w : ℂ) (t : ℝ) := w + t • (z-w)

lemma line_zero (z w : ℂ) : line z w 0 = w := by simp [line]
lemma line_one (z w : ℂ) : line z w 1 = z := by simp [line]

lemma line_deriv (z w : ℂ) (t : ℝ) : HasDerivAt (line z w) (z-w) t := by
  have h := (hasDerivAt_const t w).add ((hasDerivAt_id' t).smul_const (z-w))
  rw [one_smul,zero_add] at h
  exact h

lemma line_high (hz : R ≤ z.im) (hw : R ≤ w.im) (ht : t ∈ Icc (0:ℝ) 1) :
    R ≤ (line z w t).im := by
  simp only [line,Complex.add_im,Complex.smul_im,Complex.sub_im,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hz ht.1,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr ht.2)]

lemma norm_high (hz : R ≤ z.im) : R ≤ ‖z‖ :=
  hz.trans ((le_abs_self _).trans (Complex.abs_im_le_norm z))

lemma segment_bound {f : ℝ → ℂ} {v : ℝ → ℂ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, ‖v t‖ ≤ B) : ‖f 1 - f 0‖ ≤ B :=
  norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := v)
    (fun t ht => (h t ht).hasDerivWithinAt) (fun t ht => hv t (Ico_subset_Icc_self ht))

lemma pull_diff (hr : 0 < R) (hz : R/2 ≤ z.im) (hw : R/2 ≤ w.im) :
    ‖pull z - pull w‖ ≤ 32/R^3 * ‖z-w‖ := by
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := norm_high (line_high hz hw ht)
  have hh := segment_bound (f := fun t => pull (line z w t))
    (v := fun t => rate (line z w t) (z-w))
    (fun t ht => pull_deriv (line_deriv z w t) ((half_pos hr).trans_le (hn t ht)))
    (fun t ht => rate_bound hr (hn t ht) (z-w))
  rwa [line_one,line_zero] at hh

lemma far (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hy : R ≤ y.im) :
    R/2 ≤ (y - (1/2:ℝ) • x).im ∧ R/2 ≤ (y + (1/2:ℝ) • x).im := by
  have h := abs_le.mp ((Complex.abs_im_le_norm x).trans hx)
  simp only [Complex.sub_im,Complex.add_im,Complex.smul_im,smul_eq_mul]
  constructor <;> linarith only [h.1,h.2,hR,hy]

lemma far_rate (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hy : R ≤ y.im) (d : ℂ) :
    ‖rate (y - (1/2:ℝ) • x) d - rate (y + (1/2:ℝ) • x) d‖ ≤ 384/R^4 * ‖x‖ * ‖d‖ := by
  obtain ⟨hm,hp⟩ := far hR hx hy
  have hh := rate_diff (by linarith only [hR] : 0 < R) (norm_high hm) (norm_high hp) d
  rwa [show (y - (1/2:ℝ) • x) - (y + (1/2:ℝ) • x) = -x by module,norm_neg] at hh

lemma outer_tidal (hR : 10000 ≤ R) (hx : ‖x‖ ≤ 100) (hy : R ≤ y.im) (hy' : R ≤ y'.im) :
    ‖TF x y - TF x y'‖ ≤ 192/R^4 * ‖x‖ * ‖y-y'‖ := by
  let m := fun t => line y y' t - (1/2:ℝ) • x
  let p := fun t => line y y' t + (1/2:ℝ) • x
  let v := fun t => (1/2:ℝ) • (rate (m t) (y-y') - rate (p t) (y-y'))
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun t => TF x (line y y' t)) (v t) t := by
    have hd : HasDerivAt m (y-y') t := (line_deriv y y' t).sub_const _
    have he : HasDerivAt p (y-y') t := (line_deriv y y' t).add_const _
    obtain ⟨hm,hp⟩ := far hR hx (line_high hy hy' ht)
    have hr : 0 < R/2 := by linarith only [hR]
    exact ((pull_deriv hd (hr.trans_le (norm_high hm))).sub
      (pull_deriv he (hr.trans_le (norm_high hp)))).const_smul (1/2:ℝ)
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖v t‖ ≤ 192/R^4 * ‖x‖ * ‖y-y'‖ := by
    rw [show v t = (1/2:ℝ) • (rate (m t) (y-y') - rate (p t) (y-y')) from rfl,
      norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact (mul_le_mul_of_nonneg_left (far_rate hR hx (line_high hy hy' ht) (y-y'))
      (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (by ring)
  have he := segment_bound hh hv
  rwa [line_one,line_zero] at he

end Tide

end ThreeBody.Release.Escape
