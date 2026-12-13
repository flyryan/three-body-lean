module

public import ThreeBody.RateInputs

/-! # Comparing shape and dilation, including the singular endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
open Round Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Z : Bodies E} {F : Gaps} {T t L : ℝ}
variable {q v : ℝ → Bodies E}

namespace Fall

def missing (T : ℝ) (q : ℝ → Bodies E) (t : ℝ) := 1-score (q (T-t))

variable (H : Fall M T q v)
include H

lemma missing_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (missing T q) (Round.rate (q (T-t)) (v (T-t))) t := by
  have hs := Reverse.inside ht
  have hd : HasDerivAt (fun u => score (q u)) (Round.rate (q (T-t)) (v (T-t))) (T-t) :=
    hasDerivWithinAt_univ.mp
      (score_deriv (H.speed _ hs).hasDerivWithinAt (H.rank _ (Ioo_subset_Ico_self hs)))
  simpa only [neg_neg] using! (Reverse.speed hd).const_sub 1

lemma missing_end : Tendsto (missing T q) (𝓝[<] T) (𝓝 (missing T q T)) := by
  have hc := (H.score_slope (left_mem_Ico.mpr H.time)).Ioi_of_Ici.continuousWithinAt.tendsto
  simpa only [missing,sub_self,Function.comp_def] using!
    (hc.comp (Reverse.left T)).const_sub 1

omit H in
lemma scalar_readings (T : ℝ) (q v : ℝ → Bodies E) (h : M.Represents F) (t : ℝ) :
    (outward F T q v).I t = M.spread (q (T-t)) ∧
    (outward F T q v).radial t = M.inward (q (T-t)) (v (T-t)) ∧
    (outward F T q v).h F.frame t = M.energyOf (q (T-t)) (v (T-t)) := by
  simp only [outward,Path.I,Path.radial,Path.h,Path.energy2,Masses.energyOf,Masses.inward,
    M.spread_eq h,M.relative_eq h,M.binding_eq h,norm_neg,inner_neg_right,neg_add,and_self]

lemma rate_lower_at {a ρ : ℝ} (h : M.Represents F) (hz : triangle Z) (he : Uniform.equilateral Z)
    (hl : 1 ≤ L)
    (hb : 2*M.energyOf (q 0) (v 0)*√(M.spread (q 0)) ≤ (L-1)*kappa M)
    (ha : a ≤ score (q 0)) (hρ : 0 < ρ) (hcost : cost L ρ ≤ multiplier a)
    (ht : t ∈ Ioo 0 T) :
    let P := outward F T q v
    M.light*ρ * missing T q t * P.radial t ≤
      P.drift (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z := by
  let P := outward F T q v
  have G : Flight F.frame T P := H.flight h
  let u := (F.project Z).1
  let w := (F.project Z).2
  let j := Uniform.d12 Z
  have hj : 0 < j := ref_pos hz he
  let k := M.light*ρ
  have hk : 0 < k := mul_pos M.light_pos hρ
  have hstart : Tendsto (fun t => -k*|P.radial t|) (𝓝[>] 0) (𝓝 0) := by
    have hr := start_tendsto H.time G.radial_cont
    rw [G.radial_zero] at hr
    simpa only [abs_zero,mul_zero] using hr.abs.const_mul (-k)
  have hscale : 2*P.h F.frame T*√(P.I T) ≤ (L-1)*kappa M := by
    obtain ⟨ha,_,hc⟩ := scalar_readings T q v h T
    rw [sub_self] at ha hc
    rw [hc,ha]
    exact hb
  let g := fun t => P.driftRate F.frame u w t/j - k*
    (Round.rate (q (T-t)) (v (T-t))*P.radial t+
      missing T q t*(F.frame.V (P.x t) (P.y t)+2*P.h F.frame T))
  apply sub_nonneg.mp
  refine open_barrier (g := g)
    (f := fun t => P.drift u w t/j - k * missing T q t * P.radial t)
    hstart ?_ ?_ ?_ ht
  · intro s hs
    have hh : 0 ≤ P.drift u w s/j :=
      div_nonneg (G.drift_nonneg (best h hz he) hs) hj.le
    have hr := score_range (H.rank _ (Ioo_subset_Ico_self (Reverse.inside hs)))
    have hx : missing T q s * P.radial s ≤ |P.radial s| := by
      apply le_trans (mul_le_mul_of_nonneg_left (le_abs_self _)
        (sub_nonneg.mpr hr.2))
      exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hr.1.le)
    linarith only [hh,mul_le_mul_of_nonneg_left hx hk.le]
  · intro s hs
    convert! ((G.drift_deriv u w hs).div_const j).sub
      (((H.missing_deriv hs).const_mul k).mul (G.radial_deriv hs)) using 1
    unfold g
    ring
  intro s hs hn
  have hu := Ioo_subset_Ico_self (Reverse.inside hs)
  have C := H.later hu
  rw [sub_sub_cancel] at C
  exact G.drift_rule_at h hs hl hscale C (H.rank _ hu) hz he
    (ha.trans (H.score_mono (left_mem_Ico.mpr H.time) hu hu.1)) hρ hcost rfl rfl
    (by simp only [P,outward,neg_neg,Prod.mk.eta]) hn

lemma rate_lower (h : M.Represents F) (hz : triangle Z) (he : Uniform.equilateral Z)
    (hl : 1 ≤ L)
    (hb : 2*M.energyOf (q 0) (v 0)*√(M.spread (q 0)) ≤ (L-1)*kappa M)
    (ht : t ∈ Ioo 0 T) :
    let P := outward F T q v
    coeff M.light L * missing T q t * P.radial t ≤
      P.drift (F.project Z).1 (F.project Z).2 t / Uniform.d12 Z := by
  simp only [base_coeff]
  exact H.rate_lower_at h hz he hl hb (score_range (H.rank _ (left_mem_Ico.mpr H.time))).1.le
    (div_pos one_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hl))) (base_cost hl) ht

end Fall
end ThreeBody
