module

public import ThreeBody.EscapeDriftRates

/-! # Closing each of the four continuation bounds with strict slack -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

namespace Drift

namespace Budget
variable (D : Budget A R δ)
include D

lemma room_F : A^2 + 3*A^2*linear A < (linear A)^2 := by
  have h : 1 < linear A := D.large.trans_lt D.more
  have hh := mul_lt_mul_of_pos_left h (sq_pos_of_pos D.ap)
  have he : (linear A)^2 = 8*A^2*linear A := by unfold linear; ring
  nlinarith only [hh,he,sq_pos_of_pos D.ap]

lemma room_v : A + 1/2 < linear A := by
  unfold linear
  nlinarith only [D.large]

lemma room_y : A + 2*A*linear A < quadratic A := by
  have h : 1 < linear A := D.large.trans_lt D.more
  unfold quadratic
  linarith only [mul_lt_mul_of_pos_left h D.ap,D.ap]

lemma close_F (ht : 0 ≤ t) (hf : √(F 0) ≤ A*δ)
    (hr : F t ≤ F 0 + 3*A^2*linear A*δ^2*(1+t)*t) :
    √(F t) < linear A*δ*(1+t) := by
  have ha := D.ap
  have hb := D.bp
  have hd := D.delta
  have hi : 1 ≤ (1+t)^2 := one_le_pow₀ (by linarith only [ht])
  have h₀ : F 0 ≤ (A*δ)^2 := (sqrt_le_iff.mp hf).2
  rw [sqrt_lt' (by positivity)]
  calc
    _ ≤ (A*δ)^2 * (1+t)^2 + 3*A^2*linear A*δ^2*(1+t)*(1+t) := by
      exact hr.trans (add_le_add (h₀.trans (le_mul_of_one_le_right (sq_nonneg _) hi))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)))
    _ = (A^2 + 3*A^2*linear A)*δ^2*(1+t)^2 := by ring
    _ < (linear A)^2*δ^2*(1+t)^2 := by
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right D.room_F (by positivity))
        (by positivity)
    _ = _ := by ring

lemma close_h (hh : |h 0| ≤ A*δ) (ht : |h t - h 0| ≤ δ/2) : |h t| < 2*A*δ := by
  have ha := mul_le_mul_of_nonneg_right D.large D.delta.le
  have hq : |h t| ≤ |h t-h 0| + |h 0| := by
    simpa only [Real.norm_eq_abs] using norm_le_norm_sub_add (h t) (h 0)
  linarith only [ha,hq,hh,ht,D.delta]

lemma close_v (ht : 0 ≤ t) (hv : ‖v 0‖ ≤ A*δ)
    (hr : ‖v t‖ ≤ ‖v 0‖ + δ/2*t) : ‖v t‖ < linear A*δ*(1+t) := by
  have hh := mul_lt_mul_of_pos_right D.room_v D.delta
  have hd := D.delta
  have ha := mul_nonneg (mul_pos D.ap hd).le ht
  linarith only [hr,hv,hh,mul_le_mul_of_nonneg_right hh.le ht,hd,ha]

lemma close_y (ht : 0 ≤ t) (hy : ‖y 0‖ ≤ A*δ)
    (hr : ‖y t‖ ≤ ‖y 0‖ + 2*A*linear A*δ*(1+t)*t) :
    ‖y t‖ < quadratic A*δ*(1+t)^2 := by
  have ha := D.ap
  have hb := D.bp
  have hd := D.delta
  have hi : 1 ≤ (1+t)^2 := one_le_pow₀ (by linarith only [ht])
  calc
    _ ≤ A*δ*(1+t)^2 + 2*A*linear A*δ*(1+t)*(1+t) := by
      exact hr.trans (add_le_add (hy.trans (le_mul_of_one_le_right (by positivity) hi))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (by positivity)))
    _ = (A + 2*A*linear A)*δ*(1+t)^2 := by ring
    _ < _ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right D.room_y hd) (by positivity)

end Budget
end Drift

end ThreeBody.Release.Escape
