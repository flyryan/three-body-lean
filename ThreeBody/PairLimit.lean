module

public import ThreeBody.PairBarrier

/-! # Angular comparison up to a direct triple collision -/
@[expose] public section
noncomputable section
open Set Real Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody.Axis
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E} {T : ℝ} {q v : ℝ → Bodies E}

def target (M : Masses) := ((M.m₂-M.m₃)*(1/3))/(2*((M.m₂+M.m₃)*√(1/12)))

theorem area_score (M : Masses) (hq : triangle Q) :
    √(area2 (x Q) (y M Q)) / sumSq Q = (M.m₂+M.m₃)*√(Round.score Q/12) := by
  rw [area_eq,sqrt_mul (sq_nonneg _),sqrt_sq (add_pos M.h₂ M.h₃).le]
  have hh := sum_pos hq
  have hd := Round.det_pos hq
  have he : Round.score Q/12 = (Round.sides Q).det/(sumSq Q)^2 := by
    rw [Round.score,Round.half_eq]
    field_simp
    ring
  rw [he,sqrt_div hd.le,sqrt_sq hh.le,mul_div_assoc]

theorem shear_formula (M : Masses) (hq : triangle Q) :
    shear (x Q) (y M Q) =
      ((M.m₂+M.m₃)*(d12 Q/sumSq Q-d13 Q/sumSq Q)+(M.m₂-M.m₃)*(d23 Q/sumSq Q)) /
        (2*((M.m₂+M.m₃)*√(Round.score Q/12))) := by
  rw [← area_score M hq,← sub_div,← mul_div_assoc,← mul_div_assoc,← add_div,← projection,
    ← mul_div_assoc,div_div_div_cancel_right₀ (sum_pos hq).ne']
  unfold shear
  exact (mul_div_mul_left _ _ (show (2:ℝ) ≠ 0 by norm_num)).symm

lemma target_nonpos (h : M.m₂ ≤ M.m₃) : target M ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num))
    (mul_nonneg (by norm_num) (mul_nonneg (add_pos M.h₂ M.h₃).le (sqrt_nonneg _)))

theorem limit (H : Fall M T q v) :
    Tendsto (fun t => shear (x (q t)) (y M (q t))) (𝓝[<] T) (𝓝 (target M)) := by
  obtain ⟨ha,hb,hc⟩ := H.side_limits
  have h₁ := ((ha.sub hc).const_mul (M.m₂+M.m₃)).add (hb.const_mul (M.m₂-M.m₃))
  have h₂ := (((H.round_limit.div_const 12).sqrt).const_mul (M.m₂+M.m₃)).const_mul 2
  have hp : 0 < 2*((M.m₂+M.m₃)*√(1/12)) :=
    mul_pos (by norm_num) (mul_pos (add_pos M.h₂ M.h₃) (by positivity))
  rw [sub_self,mul_zero,zero_add] at h₁
  apply (h₁.div h₂ hp.ne').congr'
  filter_upwards [Ico_mem_nhdsLT H.time] with t ht
  exact (shear_formula M (H.rank _ ht)).symm

end ThreeBody.Axis
