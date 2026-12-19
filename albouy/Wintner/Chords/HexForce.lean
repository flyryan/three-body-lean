module

public import Chords.Count

/-! The inverse-square law and the contribution of a central mass 7/4. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


def arrow (u : V ℝ) := (len u)⁻¹ ^ 3 • u

theorem arrow_minus (u : V ℝ) : arrow (-u) = -arrow u := by
  unfold arrow len
  rw [neg_dotProduct,dotProduct_neg,neg_neg,smul_neg]

theorem arrow_zero : arrow 0=0 := by simp [arrow]

theorem arrow_twice (u : V ℝ) : arrow ((2:ℝ) • u)=(1/4:ℝ) • arrow u := by
  by_cases h : u=0
  · rw [h,smul_zero,arrow_zero,smul_zero]
  have H := (div_eq_iff (len_pos h).ne').mp (scaled h 2)
  rw [abs_of_pos (by norm_num)] at H
  unfold arrow
  rw [H,smul_smul,smul_smul,mul_inv, mul_pow]
  congr 1
  ring

def ringForce (u v w : V ℝ) :=
  arrow (u-w)+(arrow (u+v-w)+(arrow (v-w)+(arrow (-v-w)+
    (arrow (-u-w)+(arrow (-(u+v)-w)+(7/4:ℝ) • arrow (-w))))))

theorem ringForce.swap (u v w : V ℝ) : ringForce u v w=ringForce v u w := by
  unfold ringForce
  rw [add_comm v u];abel

theorem ringForce.left (u v : V ℝ) : ringForce u v u=
    arrow v+arrow (v-u)-arrow (u+v)-(2:ℝ) • arrow u-arrow ((2:ℝ) • u+v) := by
  rw [ringForce,sub_self,arrow_zero,add_sub_cancel_left,
    show -v-u= -(u+v) by abel, show -u-u= -((2:ℝ) • u) by rw [two_smul];abel,
    show -(u+v)-u= -((2:ℝ) • u+v) by rw [two_smul];abel]
  simp only [arrow_minus,arrow_twice]
  module

theorem ringForce.balance (u v : V ℝ) :
    ringForce u v (u+v)=ringForce u v u+ringForce u v v := by
  rw [ringForce.left,ringForce.swap u v v,ringForce.left,ringForce,
    show u-(u+v)= -v by abel, sub_self,arrow_zero,show v-(u+v)= -u by abel,
    show -v-(u+v)= -((2:ℝ) • v+u) by rw [two_smul];abel,
    show -u-(u+v)= -((2:ℝ) • u+v) by rw [two_smul];abel,
    show -(u+v)-(u+v)= -((2:ℝ) • (u+v)) by rw [two_smul];abel,
    show u-v= -(v-u) by abel,add_comm v u]
  simp only [arrow_minus,arrow_twice]
  module

end Chords
