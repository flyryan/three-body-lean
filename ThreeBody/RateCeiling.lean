module

public import ThreeBody.FreeMotion

/-! # Bounding expansion from the initial velocity tensor -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

def ceiling (R : Form) := |R.a|+|R.b|+|R.c|

theorem ceiling_nonneg (R : Form) : 0 ≤ ceiling R := by unfold ceiling;positivity

theorem rate_ceiling (R : Form) (x y : E) :
    R.Q x y ≤ ceiling R * (‖x‖^2+‖y‖^2) := by
  have hh : 2*R.b*⟪x,y⟫ ≤ |R.b| * (‖x‖^2+‖y‖^2) := by
    rcases le_total 0 R.b with h|h
    · rw [abs_of_nonneg h]
      have hp := sq_nonneg ‖x-y‖
      rw [norm_sub_sq_real] at hp
      linarith only [mul_nonneg h hp]
    rw [abs_of_nonpos h]
    have hp := sq_nonneg ‖x+y‖
    rw [norm_add_sq_real] at hp
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hp]
  unfold Form.Q ceiling
  linarith only [hh,mul_le_mul_of_nonneg_right (le_abs_self R.a) (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right (le_abs_self R.c) (sq_nonneg ‖y‖),
    mul_nonneg (abs_nonneg R.a) (sq_nonneg ‖y‖),mul_nonneg (abs_nonneg R.c) (sq_nonneg ‖x‖)]

lemma barrier_initial {b : ℝ} (hb : 0 < b) (hh : ceiling (P.tensor 0) ≤ b)
    (x y : E) : Form.barrier P.tensor x y (-b⁻¹) 0 ≤ 0 := by
  have ha := (rate_ceiling (P.tensor 0) x y).trans
    (mul_le_mul_of_nonneg_right hh (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [Form.barrier,zero_sub,neg_neg,sub_nonpos]
  field_simp
  linarith only [ha]

theorem shifted (H : Fan D 0 1 T P) (h₀ : Dynamics D 0 1 P 0) (hr : 0 < P.detGram 0)
    {b : ℝ} (hb : 0 < b) (hh : ceiling (P.tensor 0) ≤ b)
    (ht : t ∈ Ioo 0 T) (x y : E) :
    (1+b*t)*(P.tensor t).Q x y ≤ b*(‖x‖^2+‖y‖^2) := by
  have hc := tensor_continuous h₀ hr (continuousAt_const (y := x)) (continuousAt_const (y := y))
  have h : Form.barrier P.tensor x y (-b⁻¹) t ≤ 0 := by
    have hm : ContinuousAt (Form.barrier P.tensor x y (-b⁻¹)) 0 := by
      unfold Form.barrier
      fun_prop
    apply le_trans _ (barrier_initial hb hh x y)
    apply ge_of_tendsto (hm.continuousWithinAt (s := Ioi 0)).tendsto
    filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
    exact H.barrier_decreasing x y _ ⟨ha.1,ha.2.trans ht.2⟩ ht ha.2.le
  rw [Form.barrier,sub_nonpos,pow_two,mul_assoc] at h
  have hh' := le_of_mul_le_mul_left h (sub_pos.mpr (by linarith only [ht.1,inv_pos.mpr hb]))
  field_simp at hh'
  linarith only [hh']

end ThreeBody.Brake
