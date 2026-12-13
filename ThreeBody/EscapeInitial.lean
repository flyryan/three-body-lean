module

public import ThreeBody.EscapeEnergy

/-! # An ordinary orbit and its initial labeled triangle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

lemma assembled_ordinary (ha : 0 < a) {x y : ℂ} (hx : 0 < ‖x‖)
    (hm : 0 < ‖y - (1/2:ℝ) • x‖) (hp : 0 < ‖y + (1/2:ℝ) • x‖) :
    Sundman.ordinary (assemble a x y) := by
  rw [Sundman.ordinary,Gaps.regular,gap_sum,leftGap,rightGap,base_eq,minus_eq,plus_eq]
  simp only [norm_smul_of_nonneg ha.le]
  exact ⟨mul_pos ha hx, mul_pos ha hm, mul_pos ha hp⟩

lemma assembled_triangle (ha : 0 < a) {x y : ℂ} (hc : 0 < cross x y) :
    triangle (assemble a x y) := by
  rw [triangle,Variational.independent,leftGap,rightGap,base_eq,minus_eq]
  have h (u v : ℂ) : ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2 = cross u v ^ 2 := by
    rw [← complex_area]
    unfold cross
    ring
  have hd : cross x (y - (1/2:ℝ) • x) = cross x y := by
    simp only [cross,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [h,cross_scale,hd]
  positivity

lemma order_third {x y : ℂ} (hd : 0 < ⟪x,y⟫) :
    ‖y - (1/2:ℝ) • x‖ < ‖y + (1/2:ℝ) • x‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_sub_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_comm x y]
  linarith only [hd]

lemma assembled_order (ha : 0 < a) {x y : ℂ} (hd : 0 < ⟪x,y⟫)
    (hp : ‖y + (1/2:ℝ) • x‖ < ‖x‖) :
    Uniform.d23 (assemble a x y) < Uniform.d13 (assemble a x y) ∧
      Uniform.d13 (assemble a x y) < Uniform.d12 (assemble a x y) := by
  rw [Uniform.d23,Uniform.d13,Uniform.d12,minus_eq,plus_eq,base_eq]
  simp only [norm_smul_of_nonneg ha.le]
  exact ⟨pow_lt_pow_left₀ (mul_lt_mul_of_pos_left (order_third hd) ha) (by positivity)
    (by decide),pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hp ha) (by positivity) (by decide)⟩

lemma Jacobi.start (J : Jacobi δ e x u y v) (ha : 0 < a) (k : ℝ) :
    triangle (recover a k x y 0) ∧ scalene (recover a k x y 0) := by
  rw [recover,mul_zero]
  obtain ⟨hd,hb⟩ := assembled_order ha J.dot J.short_plus
  exact ⟨assembled_triangle ha J.area,hb.ne',(hd.trans hb).ne',hd.ne'⟩

lemma Jacobi.ordinary (J : Jacobi δ e x u y v) (ha : 0 < a) (k t : ℝ) :
    Sundman.ordinary (recover a k x y t) :=
  assembled_ordinary ha (J.base _) (J.minus _) (J.plus _)

end ThreeBody.Release.Escape
