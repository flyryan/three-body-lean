module

public import ThreeBody.BrakeTimer
public import ThreeBody.ShapeReference

/-! # Rescale a trial configuration without changing its normalized potential -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Brake
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S t r : ℝ} {P Q : Path E}

lemma resize {x y : E} (hr : D.Regular x y) {a : ℝ} (ha : 0 < a) :
    D.Regular (a • x) (a • y) ∧ D.V (a • x) (a • y) = D.V x y / a := by
  have he (i : ι) : ‖a • x + D.z i • (a • y)‖ = a*‖x + D.z i • y‖ := by
    rw [smul_comm (D.z i) a,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
  constructor
  · intro i
    rw [he]
    exact mul_pos ha (hr i)
  unfold Euler.V
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,mul_comm,div_mul_eq_div_div]

theorem trial_normalize [Nonempty ι] {x y : E} (hr : D.Regular x y)
    {h k : ℝ} (hh : 0 < h) (hk : k = D.V x y * √(‖x‖^2 + ‖y‖^2)) :
    ∃ u v : E, D.Regular u v ∧ D.V u v = h ∧ ‖u‖^2+‖v‖^2 = (k/h)^2 := by
  have hp := D.positive hr
  have ha := div_pos hp hh
  obtain ⟨hu,hv⟩ := resize hr ha
  refine ⟨_,_,hu,hv.trans (by field_simp),?_⟩
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ha,hk,div_pow,mul_pow (D.V x y),
    sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  ring

end ThreeBody.Brake
