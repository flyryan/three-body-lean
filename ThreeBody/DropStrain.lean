module

public import ThreeBody.TriangleDeadline

/-! # Two signed quantities that prevent a second exchange -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q : Bodies E}

def imbalance (M : Masses) (Q V : Bodies E) :=
  (C M Q V - A M Q V) * √(area2 (x Q) (y M Q))

lemma imbalance_zero (M : Masses) (Q : Bodies E) : imbalance M Q 0 = 0 := by
  simp [imbalance,C,A,coeff,x,y,rightGap]

lemma torque_negative (M : Masses) (hq : triangle Q) (hg : gap Q < 0) :
    torque M Q < 0 := by
  obtain ⟨ha,_,hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hw : ‖Q.2.1-Q.1‖ < ‖Q.2.2-Q.1‖ :=
    lt_of_pow_lt_pow_left₀ 2 hc.le (sub_neg.mp hg)
  have hn := (inv_lt_inv₀ (pow_pos hc 3) (pow_pos ha 3)).mpr (pow_lt_pow_left₀ hw ha.le (by decide))
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃)) (sub_neg.mpr hn))
    (sqrt_pos.mpr (positive M hq))

namespace Drop
variable (H : Drop M T q v)
include H

lemma imbalance_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => imbalance M (q s) (v s))
      ((crossForce M (q t)-along M (q t))*√(area2 (x (q t)) (y M (q t)))) t := by
  have hh := Ioo_subset_Icc_self ht
  obtain ⟨df,dg⟩ := axes_deriv M (H.speed t hh)
  obtain ⟨hv,hw⟩ := H.resolve hh
  have dr := root_deriv (v := fun s => x (v s)) df dg hv hw (positive M (H.rank t hh))
  convert! ((apex_riccati H.segment ht).sub (base_riccati H.segment ht)).mul dr using 1
  rw [Pi.sub_apply]
  ring

lemma pair_cont :
    ContinuousOn (fun s => imbalance M (q s) (v s)) (Icc 0 T) ∧
    ContinuousOn (fun s => impulse M (q s) (v s)) (Icc 0 T) := by
  have hq : ContinuousOn q (Icc 0 T) := fun s hs =>
    (H.speed s hs).continuousAt.continuousWithinAt
  obtain ⟨hx,hy⟩ := axes_cont M hq
  have hr : ContinuousOn (fun s => √(area2 (x (q s)) (y M (q s)))) (Icc 0 T) :=
    (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt
  constructor
  · exact ContinuousOn.mul (f := fun s => C M (q s) (v s) - A M (q s) (v s))
      (fun s hs => ((H.coefficients hs).2.2.sub (H.coefficients hs).1).continuousAt.continuousWithinAt) hr
  have hb : ContinuousOn (fun s => B M (q s) (v s)) (Icc 0 T) :=
    fun s hs => (H.coefficients hs).2.1.continuousAt.continuousWithinAt
  exact (hb.mul hr).congr (fun s hs => impulse_eq M (H.rank s hs) (v s))

theorem moves {r s : ℝ} (hm : M.m₁ ≤ M.m₃)
    (hr : 0 ≤ r) (hs : s ≤ T) (hrs : r < s)
    (hb : ∀ u ∈ Ioo r s, d23 (q u) < d12 (q u))
    (hg : ∀ u ∈ Ioo r s, gap (q u) < 0) :
    imbalance M (q r) (v r) < imbalance M (q s) (v s) ∧
    impulse M (q s) (v s) < impulse M (q r) (v r) := by
  have sub : Icc r s ⊆ Icc 0 T := Icc_subset_Icc hr hs
  have sub' : Ioo r s ⊆ Ioo 0 T := Ioo_subset_Ioo hr hs
  have hl := left_mem_Icc.mpr hrs.le
  have hh := right_mem_Icc.mpr hrs.le
  constructor
  · apply strictMonoOn_of_deriv_pos (convex_Icc r s) (H.pair_cont.1.mono sub) _ hl hh hrs
    rw [interior_Icc]
    intro u hu
    rw [(H.imbalance_deriv (sub' hu)).deriv]
    have ht := H.rank u (Ioo_subset_Icc_self (sub' hu))
    exact mul_pos (sub_pos.mpr (force_gap hm ht (hb u hu) (sub_neg.mp (hg u hu)).le))
      (sqrt_pos.mpr (positive M ht))
  apply strictAntiOn_of_deriv_neg (convex_Icc r s) (H.pair_cont.2.mono sub) _ hl hh hrs
  rw [interior_Icc]
  intro u hu
  rw [(H.segment.equations (sub' hu)).2.deriv]
  exact torque_negative M (H.rank u (Ioo_subset_Icc_self (sub' hu))) (hg u hu)

end Drop
end ThreeBody.Release
