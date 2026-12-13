module

public import ThreeBody.EscapeNudgeBounds

/-! # Linear control of all three state changes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {u w y v : ℂ} {h B s δ : ℝ}
namespace Nudge

namespace Room
variable (P : Room B h s)
include P

lemma change {z z' : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖scale h s • z' - z‖ ≤ ‖z'-z‖ + s := by
  have hh := P.scale_interval
  have he : scale h s • z' - z = scale h s • (z'-z) + (scale h s-1) • z := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg hh.1.le,norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hh.2.1)
    ((mul_le_mul hh.2.2 hz (norm_nonneg _) P.pos).trans_eq (mul_one _))

lemma small_U (hu : B*‖u‖^2 ≤ 1/8) (he : ‖w‖^2-h*‖u‖^2 = 1) :
    ‖U u w h s - u‖ ≤ 3*B*s := by
  rw [U]
  refine (P.change (near_origin P.big hu)).trans ?_
  rw [stepU,add_sub_cancel_left,norm_smul_of_nonneg P.pos,norm_mul,Complex.norm_I,one_mul]
  linarith only [mul_le_mul_of_nonneg_left (speed_bound P.hi he) P.pos,
    mul_le_mul_of_nonneg_right P.big P.pos,P.pos]

lemma small_W (hu : B*‖u‖^2 ≤ 1/8) (he : ‖w‖^2-h*‖u‖^2 = 1) :
    ‖W u w h s - w‖ ≤ 3*B*s := by
  rw [W]
  refine (P.change (speed_bound P.hi he)).trans ?_
  rw [stepW,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs,
    norm_mul,Complex.norm_I,one_mul]
  have ht : |h*s| ≤ B*s := by
    rw [abs_mul,abs_of_nonneg P.pos]
    exact mul_le_mul_of_nonneg_right P.size P.pos
  have hh := mul_le_of_le_one_right (abs_nonneg (h*s)) (near_origin P.big hu)
  linarith only [ht,hh,mul_le_mul_of_nonneg_right P.big P.pos,P.pos]

lemma small_V (hu : B*‖u‖^2 ≤ 1/8) (he : ‖w‖^2-h*‖u‖^2 = 1)
    (hy : 1 ≤ ‖y‖) (v : ℂ) :
    ‖adjust y v (shift u w h s) - v‖ ≤ 3*B*s := by
  have hp := zero_lt_one.trans_le hy
  obtain ⟨hl,hh⟩ := P.shifts hu he
  have hs : 0 ≤ shift u w h s := by linarith only [hl,P.pos]
  rw [adjust,add_sub_cancel_left,norm_smul_of_nonneg (by positivity :
    0 ≤ 3 * shift u w h s / (2*‖y‖^2)),norm_mul,Complex.norm_I,one_mul]
  have hu₁ := le_mul_of_one_le_left P.pos P.big
  have hu₂ := le_mul_of_one_le_right (P.pos.trans hu₁) hy
  field_simp
  linarith only [hh,hu₁,hu₂]

end Room
end Nudge

end ThreeBody.Release.Escape
