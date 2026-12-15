module

public import ThreeBody.SpaceFlyoutWaveMultiply

/-! # An algebraic test for the physical inverse cube root branch -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
lemma shifted_norm (h : ‖z-1‖ ≤ 1/4) : 3/4 ≤ ‖z‖ := by
  have hl := norm_sub_norm_le (1:ℂ) z
  rw [norm_one,norm_sub_rev] at hl
  linarith

lemma positive_branch (h : ‖w-1‖ ≤ 1/2) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ ‖(t:ℂ)*w+1‖ := by
  have hc := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
  rw [Complex.sub_re,Complex.one_re] at hc
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.add_re,Complex.one_re,Orbit.real_mul_re]
  exact le_add_of_nonneg_left (mul_nonneg ht (by linarith))

lemma difference_square (h : 1 ≤ ‖w+1‖) : ‖w-1‖ ≤ ‖w^2-1‖ := by
  rw [show w^2-1 = (w-1)*(w+1) by ring,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h

lemma inverse_estimate (hz : ‖z-1‖ ≤ 1/4) (hw : ‖w-1‖ ≤ 1/2) :
    ‖w-1/(‖z‖:ℂ)^3‖ ≤ 3*‖(conj z*z)^3*w^2-1‖ := by
  have ha := shifted_norm hz
  have hb : 1/3 ≤ ‖z‖^3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ha 3)
  have ht : 0 < ‖z‖^3 := by linarith
  have hh : (↑(‖z‖^3 : ℝ):ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hi := difference_square (positive_branch hw ht.le)
  rw [show (conj z*z)^3*w^2 = (↑(‖z‖^3 : ℝ)*w)^2 by
    rw [Complex.conj_mul',Complex.ofReal_pow];ring,←Complex.ofReal_pow]
  have eq : (↑(‖z‖^3 : ℝ):ℂ)*(w - 1/↑(‖z‖^3 : ℝ)) =
      ↑(‖z‖^3 : ℝ)*w-1 := by field_simp
  rw [←eq,norm_mul,Complex.norm_of_nonneg ht.le] at hi
  linarith only [hi,mul_le_mul_of_nonneg_right hb (norm_nonneg (w-1/↑(‖z‖^3 : ℝ)))]

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
