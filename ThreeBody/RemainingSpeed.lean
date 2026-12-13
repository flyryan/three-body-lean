module

public import ThreeBody.FirstContinuity

/-! # A velocity bound in terms of the remaining time for any release from rest -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

lemma difference_form (R : Form) (a b u w : E) (s : ℝ) :
    R.Q (a+s • u) (b+s • w)-R.Q (a-s • u) (b-s • w) =
      4*s*(⟪u,R.X a b⟫+⟪w,R.Y a b⟫) := by
  simp only [Form.Q,Form.X,Form.Y,norm_add_sq_real,norm_sub_sq_real,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a u,real_inner_comm a w,real_inner_comm b w]
  ring

lemma speed_by_form (R : Form) (a b u w : E) (hs : 0 < r)
    (ha : u = R.X a b) (hb : w = R.Y a b)
    (hn : ∀ x y : E, R.Q x y ≤ 0)
    (hl : ∀ x y : E, -(‖x‖^2+‖y‖^2)/r ≤ R.Q x y) :
    r^2*(‖u‖^2+‖w‖^2) ≤ ‖a‖^2+‖b‖^2 := by
  have h := difference_form R a b u w r
  rw [← ha,← hb,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have hu := (div_le_iff₀ hs).mp (hl (a-r • u) (b-r • w))
  have hp := mul_nonpos_of_nonpos_of_nonneg (hn (a+r • u) (b+r • w)) hs.le
  have hh : 4*r^2*(‖u‖^2+‖w‖^2) ≤ ‖a-r • u‖^2+‖b-r • w‖^2 := by
    linarith only [hu,hp,congrArg (· * r) h]
  have hx := sq_nonneg ‖a+r • u‖
  have hy := sq_nonneg ‖b+r • w‖
  simp only [norm_sub_sq_real,norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hx hy hh
  linarith only [hh,hx,hy]

theorem Contact.remaining_speed (H : Contact M T q v) (ht : t ∈ Ico 0 T) :
    (T-t)^2 * M.spread (v t) ≤ M.spread (q t) := by
  obtain ⟨F,hf⟩ := M.exists_euler
  have K := H.arc hf
  let P := massColumns F q v
  obtain ⟨ha,hb⟩ := P.representation (K.rank _ ht) (K.still _ ht)
  have hl (x y : E) : -(‖x‖^2+‖y‖^2)/(T-t) ≤ (P.tensor t).Q x y := by
    rcases ht.1.eq_or_lt with h|h
    · subst t
      rw [(H.column_rest F).zero,sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        H.time.le
    exact K.fan.lower ⟨h,ht.2⟩ x y
  rw [M.spread_eq hf,M.spread_eq hf]
  exact speed_by_form (P.tensor t) (P.x t) (P.y t) (P.v t) (P.w t) (sub_pos.mpr ht.2)
    ha hb (K.nonpos ht) hl

end ThreeBody.Release
