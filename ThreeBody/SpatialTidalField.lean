module

public import ThreeBody.SpatialTidalZone

/-! # Quantitative bounds on work and torque of the escaping mass -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal
open Burrau Flyout
variable {P Z : Triple3} {B C U W : E} {j v l : ℝ}

namespace Bounds
variable {b : Bounds M}

def field (M : Masses) (P : Triple3) :=
  (M.G*M.m₁) • (pull (P.2.1-P.1)-pull (P.2.2-P.1))

lemma relative (M : Masses) (P : Triple3) :
    pair (M.accel P) = field M P - gm M • pull (pair P) := by
  simp only [field,gm,Masses.accel,pair]
  module

lemma Zone.tide (h : b.Zone P) :
    ‖field M P‖ ≤ 2*(M.G*M.m₁)*‖pair P‖/b.gap P^3 := by
  have hm := mul_pos M.grav M.h₁
  have hd := Newton.pull_lip h.outer h.clear.2 h.clear.1
  rw [sub_sub_sub_cancel_right,←show pair P = P.2.2-P.2.1 from rfl,
    norm_sub_rev (pull _)] at hd
  rw [field,norm_smul,Real.norm_of_nonneg hm.le]
  exact (mul_le_mul_of_nonneg_left hd hm.le).trans (by apply le_of_eq; ring)

lemma Zone.torque_le (h : b.Zone P) :
    ‖moment (pair P) (field M P)‖ ≤ b.torque/b.gap P^3 := by
  have he : moment (pair P) (field M P) = (M.G*M.m₁) •
      (moment (pair P) (pull (P.2.1-P.1)) - moment (pair P) (pull (P.2.2-P.1))) := by
    ext i
    fin_cases i <;> simp [field,moment] <;> ring
  have ht := torque_line (x:=pair P) (y:=P.2.1-P.1) h.outer (fun _ hs => h.segment hs)
  rw [show P.2.1-P.1+pair P = P.2.2-P.1 by unfold pair; abel,norm_sub_rev] at ht
  have hm := mul_pos M.grav M.h₁
  rw [he,norm_smul,Real.norm_of_nonneg hm.le]
  refine (mul_le_mul_of_nonneg_left ht hm.le).trans ?_
  rw [←mul_div_assoc,torque]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.small 2) hm.le]) (pow_nonneg h.outer.le 3)

lemma Zone.work_le (h : b.Zone P) (he : specific M P Z ≤ -(gm M/b.L)) :
    |⟪pair Z,field M P⟫| ≤ b.work/b.gap P^3 := by
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left h.tide (norm_nonneg _)).trans
  rw [←mul_div_assoc,work]
  exact div_le_div_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left (confine he).2.2 (mul_pos M.grav M.h₁).le])
    (pow_nonneg h.outer.le 3)

end Bounds

end Tidal

end ThreeBody.Space
