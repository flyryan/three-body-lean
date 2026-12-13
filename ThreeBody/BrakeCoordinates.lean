module

public import ThreeBody.FirstContinuity
public import Mathlib.Analysis.Complex.Basic

/-! # Coordinates for every noncollinear triangle with labeled sides and positive scale -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

lemma across_strict (h : triangle Q) : 0 < across (distances Q) := by
  have ha : 0 < ‖leftGap Q‖ := (Variational.independent.perp h).1
  rw [across,sqrt_pos,along_actual,div_pow,sub_pos,div_lt_iff₀ (sq_pos_of_pos ha)]
  simp only [distances]
  unfold triangle Variational.independent at h
  linarith only [h]

namespace Axes
variable (A : Axes E) {a : ℝ} {z : ℂ}

def arm (z : ℂ) := z.re • A.u + exp z.im • A.w
def model (a : ℝ) (z : ℂ) : Bodies E := (0,a • A.u,a • A.u+a • A.arm z)

lemma model_gaps (a : ℝ) (z : ℂ) :
    leftGap (A.model a z) = a • A.u ∧ rightGap (A.model a z) = a • A.arm z := by
  simp [leftGap,rightGap,model]

lemma arm_size (z : ℂ) : ‖A.arm z‖^2 = z.re^2 + (exp z.im)^2 := by
  rw [arm,norm_add_sq_real]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,A.hu,A.hw,
    real_inner_smul_left,real_inner_smul_right,A.perp]
  ring

lemma arm_dot (z : ℂ) : ⟪A.u,A.arm z⟫ = z.re := by
  simp [arm,inner_add_right,real_inner_smul_right,A.perp,A.hu]

theorem model_triangle (ha : 0 < a) (z : ℂ) : triangle (A.model a z) := by
  rw [triangle,Variational.independent,(A.model_gaps a z).1,(A.model_gaps a z).2]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,A.hu,A.arm_size z,real_inner_smul_left,
    real_inner_smul_right,A.arm_dot z]
  linarith only [mul_pos (pow_pos ha 4) (sq_pos_of_pos (exp_pos z.im))]

lemma model_base (ha : 0 < a) (z : ℂ) : (distances (A.model a z)).1 = a := by
  simp only [distances,(A.model_gaps a z).1,norm_smul,Real.norm_of_nonneg ha.le,A.hu,mul_one]

lemma model_along (ha : 0 < a) (z : ℂ) : along (distances (A.model a z)) = a*z.re := by
  rw [along_actual,(A.model_gaps a z).1,(A.model_gaps a z).2,norm_smul,Real.norm_of_nonneg ha.le,
    A.hu,real_inner_smul_left,real_inner_smul_right,A.arm_dot]
  field_simp

lemma model_across (ha : 0 < a) (z : ℂ) : across (distances (A.model a z)) = a*exp z.im := by
  apply (sq_eq_sq₀ (across_strict (A.model_triangle ha z)).le (mul_pos ha (exp_pos z.im)).le).mp
  rw [across_sq (A.model_triangle ha z),A.model_along ha,(A.model_gaps a z).2,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,A.arm_size]
  ring

theorem model_surj (h : triangle Q) :
    ∃ (a : ℝ) (z : ℂ), 0 < a ∧ SameDistances (A.model a z) Q := by
  let d := distances Q
  have ha : 0 < d.1 := (Variational.independent.perp h).1
  have hb : 0 < across d := across_strict h
  let z : ℂ := ⟨along d/d.1,log (across d/d.1)⟩
  have he : A.model d.1 z = A.render d := by
    simp only [model,render,arm,z,exp_log (div_pos hb ha),smul_add,smul_smul,
      mul_div_cancel₀ _ ha.ne']
  exact ⟨d.1,z,ha,he.symm ▸ A.actual h⟩

end Axes

end ThreeBody.Release
