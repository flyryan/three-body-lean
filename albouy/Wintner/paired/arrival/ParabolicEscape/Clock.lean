module

public import ParabolicEscape.Correction
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff

def age (t : ℝ) : ℝ := t ^ (-(1/6 : ℝ))
variable {t a : ℝ}

lemma age_pos (p : 0<t) : 0 < age t := Real.rpow_pos_of_pos p _
lemma age_six (p : 0<t) : age t ^ 6 = t⁻¹ := by
  rw [age,←Real.rpow_mul_natCast p.le]
  norm_num [Real.rpow_neg_one]

lemma age_times (p : 0<t) : t * age t ^ 6 = 1 := by
  rw [age_six p,mul_inv_cancel₀ p.ne']

lemma age_log (p : 0<t) : 6 * Real.log (age t) = -Real.log t := by
  rw [age,Real.log_rpow p];ring

lemma age_deriv (p : 0<t) : HasDerivAt age (-(age t)^7/6) t := by
  have h:=Real.hasDerivAt_rpow_const (x:=t) (p:=-(1/6:ℝ)) (.inl p.ne')
  rw [Real.rpow_sub_one p.ne'] at h
  convert h using 1
  · rfl
  rw [show age t^7 = age t^6*age t from pow_succ _ 6,age_six p,age]
  ring

lemma first (p : 0<t) : HasDerivAt (fun t=> t * age t ^ 2) (2/3 * age t^2) t := by
  convert (hasDerivAt_id' t).mul ((age_deriv p).pow 2) using 1
  norm_num
  linear_combination (age t^2/3) * (age_times p)

lemma second (p : 0<t) : HasDerivAt (fun t=> (2/3:ℝ) * age t ^ 2) (-2/9 * age t^8) t := by
  convert ((age_deriv p).pow 2).const_mul (2/3:ℝ) using 1
  norm_num
  ring

lemma age_limit : Tendsto age atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)

lemma age_small (p : 0<a) : ∀ᶠ t in atTop, 0<t ∧ age t∈Ioo 0 a := by
  filter_upwards [eventually_gt_atTop 0,age_limit.eventually (gt_mem_nhds p)] with t z d
  exact ⟨z,age_pos z,d⟩

end ParabolicEscape
