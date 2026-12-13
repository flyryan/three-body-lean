module

public import ThreeBody.DropStrain

/-! # At a potential second tie, the rate of change points back into strict order -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

lemma projection_rate (M : Masses) (Q V : Bodies E) :
    (M.m₂+M.m₃)*rate Q V =
      2*(⟪x V,y M Q⟫+⟪x Q,y M V⟫) + 2*(M.m₃-M.m₂)*⟪x V,x Q⟫ := by
  rw [rate,Round.r12,Round.r13,← gap_sum,← gap_sum,y_eq,y_eq]
  simp only [x,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_right,
    real_inner_comm (rightGap V) (leftGap Q),
    real_inner_comm (rightGap V) (rightGap Q)]
  ring

lemma tie_projection (M : Masses) (he : gap Q = 0) :
    2*⟪x Q,y M Q⟫ = -(M.m₃-M.m₂)*d23 Q := by
  rw [projection M Q,show d12 Q-d13 Q = 0 from he]
  ring

lemma tie_positive (M : Masses) (he : gap Q = 0) (hb : d23 Q < d12 Q) :
    0 < ‖y M Q‖^2+mass M*d23 Q+(M.m₃-M.m₂)*⟪x Q,y M Q⟫ := by
  have hv : y M Q + M.m₃ • x Q = (M.m₂+M.m₃) • (Q.1-Q.2.1) :=
    sub_add_cancel _ _
  have hy := congrArg (fun w => ‖w‖^2) hv
  have hp := add_pos M.h₂ M.h₃
  rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (x Q) (y M Q),
    norm_smul,norm_smul,Real.norm_of_nonneg M.h₃.le,Real.norm_of_nonneg hp.le,
    norm_sub_rev Q.1 Q.2.1,mul_pow,mul_pow] at hy
  change ‖y M Q‖^2+2*(M.m₃*⟪x Q,y M Q⟫)+M.m₃^2*d23 Q =
    (M.m₂+M.m₃)^2*d12 Q at hy
  have hz : 0 ≤ d23 Q := sq_nonneg _
  have hk : 0 ≤ (M.m₂^2+4*M.m₂*M.m₃+M.m₃^2)*d23 Q := by
    have := M.h₂
    have := M.h₃
    positivity
  have h := tie_projection M he
  linarith only [hy,congrArg (M.m₂ * ·) h,congrArg ((M.m₃:ℝ) * ·) h,hk,
    mul_nonneg (mass_pos M).le hz,mul_lt_mul_of_pos_left hb (sq_pos_of_pos hp)]

lemma rate_at_tie (M : Masses) (he : gap Q = 0)
    (hu : x V = A M Q V • x Q + B M Q V • y M Q)
    (hw : y M V = (mass M * B M Q V) • x Q + C M Q V • y M Q) :
    (M.m₂+M.m₃)*rate Q V =
      2*B M Q V*(‖y M Q‖^2+mass M*d23 Q+(M.m₃-M.m₂)*⟪x Q,y M Q⟫) -
      (C M Q V-A M Q V)*(M.m₃-M.m₂)*d23 Q := by
  rw [projection_rate M Q V,hu,hw]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,real_inner_comm (y M Q) (x Q),show ‖x Q‖^2 = d23 Q from rfl]
  have h := tie_projection M he
  rw [real_inner_comm (y M Q) (x Q)] at h
  linarith only [congrArg (A M Q V * ·) h,congrArg (C M Q V * ·) h]

theorem Drop.inward_tie (H : Drop M T q v) (ht : t ∈ Icc 0 T) (hm : M.m₂ ≤ M.m₃)
    (he : gap (q t) = 0) (hb : d23 (q t) < d12 (q t))
    (hc : 0 < imbalance M (q t) (v t)) (hj : impulse M (q t) (v t) < 0) :
    rate (q t) (v t) < 0 := by
  have ha := H.rank t ht
  rw [impulse_eq M ha] at hj
  have hi := neg_of_mul_neg_left hj (sqrt_nonneg _)
  have hh := pos_of_mul_pos_left hc (sqrt_nonneg _)
  apply neg_of_mul_neg_right _ (add_pos M.h₂ M.h₃).le
  rw [rate_at_tie M he (H.resolve ht).1 (H.resolve ht).2]
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hi)
    (tie_positive M he hb)).trans_le
    (mul_nonneg (mul_nonneg hh.le (sub_nonneg.mpr hm)) (sq_nonneg _)))

end ThreeBody.Release
