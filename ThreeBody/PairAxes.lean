module

public import ThreeBody.ShapeLimit

/-! # A pair and the remaining body in Jacobi coordinates

The vector x runs from body two to body three. The vector y points
from their center of mass to body one, multiplied by their combined mass.
Thus a positive inner product means body one projects toward body three.
-/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody.Axis
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E}

def x (Q : Bodies E) := rightGap Q

def y (M : Masses) (Q : Bodies E) :=
  (M.m₂+M.m₃) • (Q.1-Q.2.1) - M.m₃ • x Q

def mass (M : Masses) := M.m₂*M.m₃*M.total/M.m₁

def area2 (a b : E) := ‖a‖^2*‖b‖^2-⟪a,b⟫^2
def shear (a b : E) := ⟪a,b⟫ / √(area2 a b)
def turn (a b v : E) := ‖a‖^2*⟪v,b⟫-⟪a,b⟫*⟪v,a⟫
def momentum (a b v : E) := turn a b v / √(area2 a b)

lemma mass_pos (M : Masses) : 0 < mass M :=
  div_pos (mul_pos (mul_pos M.h₂ M.h₃) M.total_pos) M.h₁

lemma y_eq (M : Masses) (Q : Bodies E) :
    y M Q = (-(M.m₂+M.m₃)) • leftGap Q - M.m₃ • rightGap Q := by
  unfold y x leftGap
  module

lemma area_eq (M : Masses) (Q : Bodies E) :
    area2 (x Q) (y M Q) = (M.m₂+M.m₃)^2 * (Round.sides Q).det := by
  rw [y_eq]
  simp only [area2,x,Round.sides,Round.gram,Form.det,← real_inner_self_eq_norm_sq,
    inner_sub_right,inner_sub_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (rightGap Q) (leftGap Q)]
  ring

lemma positive (M : Masses) (hq : triangle Q) : 0 < area2 (x Q) (y M Q) := by
  rw [area_eq]
  exact mul_pos (sq_pos_of_pos (add_pos M.h₂ M.h₃)) hq

theorem projection (M : Masses) (Q : Bodies E) :
    2*⟪x Q,y M Q⟫ = (M.m₂+M.m₃)*(d12 Q-d13 Q) + (M.m₂-M.m₃)*d23 Q := by
  rw [y_eq,d12,d13,d23,← gap_sum,norm_add_sq_real]
  simp only [x,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (rightGap Q) (leftGap Q)]
  unfold rightGap leftGap
  ring

theorem closer (h : M.m₂ ≤ M.m₃) (hp : 0 < ⟪x Q,y M Q⟫) :
    ‖Q.2.2-Q.1‖ < ‖Q.2.1-Q.1‖ := by
  have hh := projection M Q
  have hz : 0 ≤ d23 Q := sq_nonneg _
  have hs := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hz
  have hd : 0 < d12 Q-d13 Q := pos_of_mul_pos_right
    (show 0 < (M.m₂+M.m₃)*(d12 Q-d13 Q) by linarith only [hh,hp,hs])
    (add_pos M.h₂ M.h₃).le
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.mp hd)

end ThreeBody.Axis
