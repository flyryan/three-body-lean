module

public import ThreeBody.EscapeJacobi
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # An explicit variation of the near pair preserving the energy shell -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {u w y v : ℂ} {h B s δ : ℝ}
namespace Nudge

def rad (h s : ℝ) := 1-h*s^2
def scale (h s : ℝ) := (√(rad h s))⁻¹
def stepU (u w : ℂ) (s : ℝ) := u + s • (Complex.I*w)
def stepW (u w : ℂ) (h s : ℝ) := w - (h*s) • (Complex.I*u)
def U (u w : ℂ) (h s : ℝ) := scale h s • stepU u w s
def W (u w : ℂ) (h s : ℝ) := scale h s • stepW u w h s
def gain (u w : ℂ) (h s : ℝ) := 1 + 2*h*‖u‖^2 - 2*h*s*cross u w
def shift (u w : ℂ) (h s : ℝ) := s * gain u w h s / rad h s
def adjust (y v : ℂ) (d : ℝ) := v + (3*d/(2*‖y‖^2)) • (Complex.I*y)

lemma rad_one (hn : h ≤ 0) (s : ℝ) : 1 ≤ rad h s := by
  unfold rad
  linarith only [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg s)]

lemma scale_sq (hn : h ≤ 0) (s : ℝ) : scale h s ^ 2 = (rad h s)⁻¹ := by
  rw [scale,inv_pow,sq_sqrt (zero_le_one.trans (rad_one hn s))]

lemma raw_shell (u w : ℂ) (h s : ℝ) :
    ‖stepW u w h s‖^2-h*‖stepU u w s‖^2 = rad h s * (‖w‖^2-h*‖u‖^2) := by
  simp only [stepU,stepW,rad,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,smul_eq_mul]
  ring

lemma raw_spin (u w : ℂ) (h s : ℝ) :
    cross (stepU u w s) (stepW u w h s) =
      (1+h*s^2)*cross u w - s*(‖w‖^2+h*‖u‖^2) := by
  simp only [stepU,stepW,cross,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,smul_eq_mul]
  ring

lemma scaled_cross (x z : ℂ) (r : ℝ) : cross (r • x) (r • z) = r^2 * cross x z := by
  simp only [cross,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  ring

lemma shell (hn : h ≤ 0) (he : ‖w‖^2 - h*‖u‖^2 = 1) (s : ℝ) :
    ‖W u w h s‖^2 - h*‖U u w h s‖^2 = 1 := by
  have hr := zero_lt_one.trans_le (rad_one hn s)
  rw [W,U,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,scale_sq hn]
  rw [mul_left_comm h,← mul_sub,raw_shell,he,mul_one,inv_mul_cancel₀ hr.ne']

lemma spin (hn : h ≤ 0) (he : ‖w‖^2 - h*‖u‖^2 = 1) (s : ℝ) :
    cross (U u w h s) (W u w h s) = cross u w - shift u w h s := by
  have hr := zero_lt_one.trans_le (rad_one hn s)
  rw [U,W,scaled_cross,scale_sq hn,raw_spin,shift]
  field_simp
  unfold gain rad
  linear_combination -s * he

lemma corrected (hy : 1 ≤ ‖y‖) (v : ℂ) (d : ℝ) :
    cross y (adjust y v d) = cross y v + 3*d/2 := by
  have hp := zero_lt_one.trans_le hy
  have hx (a : ℝ) : cross y (v + a • (Complex.I*y)) = cross y v + a*‖y‖^2 := by
    simp only [cross,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.smul_re,Complex.smul_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,smul_eq_mul]
    ring
  rw [adjust,hx]
  field_simp

end Nudge

end ThreeBody.Release.Escape
