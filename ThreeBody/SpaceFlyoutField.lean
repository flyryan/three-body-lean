module

public import ThreeBody.SpaceFlyoutBounds

/-! # The differential inequalities for the third body and for the inner spin. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open Burrau
namespace Flyout

variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S t s z u v a b c d r e k L j : ℝ}

lemma left_mul (M : Masses) : (M.m₂+M.m₃)*left M = M.m₂ := by
  rw [left,mul_div_cancel₀ _ (add_pos M.h₂ M.h₃).ne']
lemma right_mul (M : Masses) : (M.m₂+M.m₃)*right M = M.m₃ := by
  rw [right,mul_div_cancel₀ _ (add_pos M.h₂ M.h₃).ne']

lemma offset_accel (M : Masses) (P : Triple3) :
    offset M (M.accel P) =
      (M.G*M.total) • (left M • pull (P.2.1-P.1) + right M • pull (P.2.2-P.1)) := by
  apply smul_right_injective E (add_pos M.h₂ M.h₃).ne'
  change (M.m₂+M.m₃) • _ = (M.m₂+M.m₃) • _
  rw [offset_eq,smul_sub,smul_add,smul_smul,smul_smul,left_mul,right_mul,
    smul_comm (M.m₂+M.m₃) (M.G*M.total),smul_add,smul_smul,smul_smul,left_mul,right_mul]
  simp only [Masses.accel,Masses.total]
  module

lemma Room.pull_le (h : Room M L P) :
    ‖offset M (M.accel P)‖ ≤ factor M / ‖offset M P‖^2 := by
  have hm := mul_pos M.grav M.total_pos
  rw [offset_accel,norm_smul,Real.norm_of_nonneg hm.le,factor,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (left_pos M).le,
    Real.norm_of_nonneg (right_pos M).le]
  have hp := Newton.Tight.pull_size (show 0 < ‖P.2.1-P.1‖ by linarith [h.pos,h.clear.1])
    le_rfl
  have hq := Newton.Tight.pull_size (show 0 < ‖P.2.2-P.1‖ by linarith [h.pos,h.clear.2])
    le_rfl
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hp (left_pos M).le)
    (mul_le_mul_of_nonneg_left hq (right_pos M).le)) ?_
  simpa only [mul_one_div] using h.square

lemma torque_eq (M : Masses) (P : Triple3) :
    Burrau.turn P (M.accel P) =
      (M.G*M.m₁)*(det (pair P) (pull (P.2.1-P.1)) - det (pair P) (pull (P.2.2-P.1))) := by
  have hp : pair (M.accel P) = (M.G*M.m₁) • (pull (P.2.1-P.1)-pull (P.2.2-P.1)) -
      (M.G*(M.m₂+M.m₃)/‖pair P‖^3) • pair P := by
    rw [show M.G*(M.m₂+M.m₃)/‖pair P‖^3 = M.G*(M.m₂+M.m₃)*(‖pair P‖^3)⁻¹ from div_eq_mul_inv ..,
      mul_smul (M.G*(M.m₂+M.m₃)),show (‖pair P‖^3)⁻¹ • pair P = pull (pair P) by rfl]
    simp only [pair,Masses.accel]
    module
  rw [Burrau.turn,hp]
  simp only [det,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma Room.torque (h : Room M L P) :
    |Burrau.turn P (M.accel P)| ≤ (3/2 * (M.G*M.m₁)*L^2)/(‖offset M P‖-L)^3 := by
  have hd : 0 < ‖offset M P‖-L := by linarith only [h.pos,h.large]
  have hq := Early.transverse (x:=pair P) (y:=P.2.1-P.1) hd (fun _ hu => h.segment hu)
  rw [show P.2.1-P.1+pair P = P.2.2-P.1 by unfold pair; abel] at hq
  have h₁ := mul_pos M.grav M.h₁
  rw [torque_eq,abs_mul,abs_of_pos h₁,abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left hq h₁.le).trans
  rw [←mul_div_assoc,←mul_assoc,mul_comm _ (3/2:ℝ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.small 2)
      (mul_nonneg (by norm_num) h₁.le)) (by positivity)

end Flyout

end ThreeBody.Space
