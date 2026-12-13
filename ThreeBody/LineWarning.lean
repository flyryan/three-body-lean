module

public import ThreeBody.TriangleDeadline
public import ThreeBody.FirstContact

/-! # Arbitrarily short remaining time certificates before every kind of lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def sheet (M : Masses) (Q : Bodies E) := area2 (x Q) (y M Q)

lemma sheet_cont (M : Masses) : Continuous (sheet (E := E) M) := by
  unfold sheet area2 x y
  unfold x rightGap
  fun_prop

theorem line_sheet (M : Masses) (h : lineup Q) : sheet M Q ≤ 0 := by
  rw [sheet,area_eq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (le_of_not_gt ((line_iff Q).mp h))

lemma sheet_deriv (H : Segment M T q v) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => sheet M (q u)) (2*(A M (q t) (v t)+C M (q t) (v t))*sheet M (q t)) t := by
  obtain ⟨dx,dy⟩ := axes_deriv M (H.speed t ht)
  obtain ⟨hx,hy⟩ := resolves H ht
  exact area_deriv (v := fun u => x (v u)) dx dy hx hy

theorem warning (H : Segment M T q v) (ht : 0 < T)
    (hc : ContinuousOn q (Icc 0 T)) (hl : lineup (q T)) (b : ℝ) :
    ∃ t ∈ Ioo 0 T, A M (q t) (v t) < -b ∨ C M (q t) (v t) < -b := by
  by_contra! hh
  have hc' : ContinuousOn (fun s => sheet M (q s) * exp (4*b*s)) (Icc 0 T) :=
    ((sheet_cont M).comp_continuousOn hc).mul (continuousOn_const.mul continuousOn_id).rexp
  have hd (t : ℝ) (hu : t ∈ Ioo 0 T) :=
    (sheet_deriv H hu).mul (((hasDerivAt_id' t).const_mul (4*b)).exp)
  have hm : MonotoneOn (fun s => sheet M (q s) * exp (4*b*s)) (Icc 0 T) := by
    apply mono_closed hc' hd
    intro u hu
    have hp : 0 < sheet M (q u) := positive M (H.rank _ (Ioo_subset_Ico_self hu))
    have hs : 0 ≤ 2*(A M (q u) (v u)+C M (q u) (v u))+4*b := by
      linarith only [(hh u hu).1,(hh u hu).2]
    linarith only [mul_nonneg (mul_nonneg hs hp.le) (exp_pos (4*b*u)).le]
  have he := hm (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  have hp : 0 < sheet M (q 0) := positive M (H.rank _ (left_mem_Ico.mpr ht))
  exact (mul_pos hp (exp_pos _)).not_ge (he.trans
    (mul_nonpos_of_nonpos_of_nonneg (line_sheet M hl) (exp_pos _).le))

end ThreeBody.Release
