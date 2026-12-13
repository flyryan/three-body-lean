module

public import ThreeBody.ReleaseEnergy

/-! # A nonzero angular impulse on the closest pair prevents a collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

def pairWeight (M : Masses) := M.m₂*M.m₃/M.total
def clearance (M : Masses) (j : ℝ) := pairWeight M*j^2/(2*allForces M)

lemma weight_pos (M : Masses) : 0 < pairWeight M :=
  div_pos (mul_pos M.h₂ M.h₃) M.total_pos

lemma clearance_pos (M : Masses) {j : ℝ} (hj : j ≠ 0) : 0 < clearance M j :=
  div_pos (mul_pos (weight_pos M) (sq_pos_of_ne_zero hj)) (mul_pos (by norm_num) (all_pos M))

lemma pair_lower (M : Masses) (V : Bodies E) : pairWeight M * ‖x V‖^2 ≤ M.spread V := by
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have ht := M.total_pos
  simp only [pairWeight,x,rightGap,Masses.spread,Masses.relative,real_inner_self_eq_norm_sq]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)

theorem impulse_sq (hq : triangle Q) (hs : ∀ u w, M.angular Q V u w = 0) :
    impulse M Q V ^ 2 + ⟪x V,x Q⟫^2 = ‖x Q‖^2 * ‖x V‖^2 := by
  have h := (components_eq hq hs).1
  rw [impulse_eq M hq,mul_pow,sq_sqrt (positive M hq).le,h,norm_add_sq_real]
  simp only [area2,inner_add_left,real_inner_smul_left,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq,real_inner_comm (y M Q) (x Q)]
  ring

theorem Drop.pair_clearance (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    clearance M (impulse M (q t) (v t)) ≤ ‖x (q t)‖ := by
  have hp : 0 < ‖x (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hj := impulse_sq (H.rank t ht) (H.no_spin ht)
  have hk := H.speed_limit ht ha hb
  rw [clearance,div_le_iff₀ (mul_pos (by norm_num) (all_pos M))]
  calc
    _ ≤ pairWeight M*(‖x (q t)‖^2 * ‖x (v t)‖^2) := by
      rw [← hj]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (weight_pos M).le
    _ = ‖x (q t)‖*(pairWeight M * ‖x (v t)‖^2 * ‖x (q t)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (pair_lower M (v t)) hp.le).trans hk) hp.le

theorem Drop.separation (H : Drop M T q v) (hg : Guard M (q 0)) (hr : r ∈ Icc 0 T)
    (hc : Committed M (q r) (v r)) (ht : t ∈ Icc r T) :
    clearance M (impulse M (q r) (v r)) ≤ ‖x (q t)‖ ∧
    d23 (q t) < d12 (q t) ∧ d12 (q t) < d13 (q t) := by
  have hh : t ∈ Icc 0 T := ⟨hr.1.trans ht.1,ht.2⟩
  have ha := H.guarded hg hh
  have hb := sub_neg.mp (H.no_return hg hr hc ht)
  refine ⟨?_,ha,hb⟩
  have hj : impulse M (q t) (v t) ≤ impulse M (q r) (v r) := by
    rcases ht.1.eq_or_lt with he|he
    · rw [he]
    exact (H.moves hg.1 hr.1 ht.2 he
      (fun u hu => H.guarded hg ⟨hr.1.trans hu.1.le,hu.2.le.trans ht.2⟩)
      (fun u hu => H.no_return hg hr hc ⟨hu.1.le,hu.2.le.trans ht.2⟩)).2.le
  apply le_trans _ (H.pair_clearance hh ha.le (ha.trans hb).le)
  have hsq := pow_le_pow_left₀ (neg_nonneg.mpr hc.2.2) (neg_le_neg hj) 2
  rw [neg_sq,neg_sq] at hsq
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (weight_pos M).le)
    (mul_pos (by norm_num) (all_pos M)).le

end ThreeBody.Release
