module

public import ThreeBody.ReadingResidual

/-! # From the exact integer comparison to an operator bound -/
@[expose] public section
noncomputable section
namespace ThreeBody.Recovery.Stored

variable {d : Data} {D L M : ℤ} {i : Fin 12} {b : Row}
  {v : State} {y : Report}

lemma scale_pos : (0:ℝ) < scale := by unfold scale; positivity
lemma divisor_pos : (0:ℝ) < divisor := by unfold divisor; positivity

def q (L M : ℤ) : ℝ := 1 - (M:ℝ) / ((L:ℝ)*divisor)

theorem below (hL : 0 < L) (hM : 0 < M) : q L M < 1 := by
  have := divisor_pos
  exact sub_lt_self _ (by positivity)

lemma charge_eq (hD : 0 < D) (hb : b.length=14) :
    (budget d i b D : ℝ) = 4*(D:ℝ)^2 * charge d D i b := by
  rw [charge,toll_eq hb]
  unfold budget
  push_cast
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  field_simp
  ring

lemma charge_le (hD : 0 < D) (hL : 0 < L) (hb : b.length=14)
    (hw : within d i b D L M) : charge d D i b ≤ (divisor:ℝ)*scale*q L M := by
  have hd : 0 < (D:ℝ) := by exact_mod_cast hD
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  have hp := divisor_pos
  apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ)*(4*(D:ℝ)^2) by positivity)
  rw [mul_assoc (L:ℝ),←charge_eq hD hb]
  calc
    _ ≤ 4*(D:ℝ)^2*scale*((L:ℝ)*divisor-M) := by unfold within at hw; exact_mod_cast hw
    _ = _ := by unfold q; field_simp

theorem contraction (hD : 0 < D) (hL : 0 < L) (hb : b.length=14)
    (ha : d.linear.length=12) (hc : d.quad.length=78)
    (hw : within d i b D L M) (hy : Tangent d D v y) :
    |v i - applyRow b y / divisor| ≤ q L M * ‖v‖ := by
  have hp := mul_pos divisor_pos scale_pos
  apply le_of_mul_le_mul_left _ hp
  rw [←abs_of_pos hp,←abs_mul,abs_of_pos hp,mul_sub,
    show (divisor:ℝ)*scale*(applyRow b y / divisor) = scale*applyRow b y by
      have := divisor_pos;field_simp]
  exact (row_bound hb ha hc hD hy i).trans (by
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (charge_le hD hL hb hw) (norm_nonneg _))

end ThreeBody.Recovery.Stored
