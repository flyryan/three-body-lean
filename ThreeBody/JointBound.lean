module

public import ThreeBody.JointDrop

/-! # Bounds for all three components of the symmetric rate matrix -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

lemma form_bound (A : Axes E) (R : Form) (hr : 0 < r)
    (hu : ∀ x y : E, R.Q x y ≤ 0)
    (hl : ∀ x y : E, -(‖x‖^2+‖y‖^2)/r ≤ R.Q x y) :
    ‖encode R‖ ≤ 1/r := by
  have h₁ := hu A.u 0
  have h₂ := hu 0 A.u
  have h₃ := hu A.u A.u
  have h₄ := hu A.u (-A.u)
  have h₅ := hl A.u 0
  have h₆ := hl 0 A.u
  simp only [Form.Q,inner_neg_right,real_inner_self_eq_norm_sq,norm_neg,A.hu,
    inner_zero_left,inner_zero_right,norm_zero,zero_pow (by decide : 2 ≠ 0),
    one_pow,mul_one,mul_zero,add_zero,zero_add,neg_div] at h₁ h₂ h₃ h₄ h₅ h₆
  have hw := one_div_pos.mpr hr
  simp only [encode,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  refine ⟨⟨h₅,h₁.trans hw.le⟩,⟨?_,?_⟩,h₆,h₂.trans hw.le⟩ <;> linarith only [h₃,h₄,h₅,h₆]

lemma form_sandwich (H : Contact M T q v) (hf : M.Represents F) (ht : t ∈ Ico 0 T)
    (x y : E) :
    -(‖x‖^2+‖y‖^2)/(T-t) ≤ ((massColumns F q v).tensor t).Q x y ∧
      ((massColumns F q v).tensor t).Q x y ≤ 0 := by
  refine ⟨?_,(H.arc hf).nonpos ht x y⟩
  rcases ht.1.eq_or_lt with hs|hs
  · subst t
    rw [(H.column_rest F).zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sub_pos.mpr ht.2).le
  exact (H.arc hf).fan.lower ⟨hs,ht.2⟩ x y

theorem tensor_bound (H : Contact M T q v) (hf : M.Represents F) (hr : 0 < r)
    (ht : 0 ≤ t) (hd : t ≤ T-r) :
    ‖(record M F q v t).2‖ ≤ 1/r := by
  have hi : t ∈ Ico 0 T := ⟨ht,hd.trans_lt (sub_lt_self _ hr)⟩
  obtain ⟨A⟩ := axes_of_triangle (H.rank _ hi)
  rw [record_at M F q v ht]
  refine (form_bound A ((massColumns F q v).tensor t) (sub_pos.mpr hi.2)
    (fun x y => (form_sandwich H hf hi x y).2)
    (fun x y => (form_sandwich H hf hi x y).1)).trans ?_
  exact one_div_le_one_div_of_le hr (by linarith only [hd])

end Edge

end ThreeBody.Release
