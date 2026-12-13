module

public import ThreeBody.KeplerTimes
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! # The angular cutoff for a unique early launch -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.Sundman.Arc
variable {θ u : ℝ}

lemma smaller_angle (ht : θ ∈ Ioc 0 π) (hθ : θ ≤ 3*sin θ)
    (hu : 0 < u) (h : u < θ) : u < 3*sin u := by
  have hp := ht.1
  have hq := div_pos hu hp
  have hs := (div_lt_one hp).mpr h
  have hc := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩
    ⟨hp.le,ht.2⟩ hp.ne (sub_pos.mpr hs) hq (by ring)
  simp only [smul_eq_mul,sin_zero,mul_zero,zero_add,div_mul_cancel₀ _ hp.ne'] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hθ hq.le,div_mul_cancel₀ u hp.ne']

lemma lower_angle : π-0.868 < 3*sin (π-0.868) ∧ cos (π-0.868) < -0.64 := by
  rw [sin_pi_sub,cos_pi_sub]
  constructor
  · linarith only [pi_lt_d4,Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 0.868)]
  have hc := Real.one_sub_sq_div_two_le_cos (x := 0.434)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-0.434^2/2) hc 2
  rw [show (0.868 : ℝ) = 2*0.434 by norm_num,cos_two_mul]
  linarith only [hh]

lemma higher_angle : 3*sin (3*π/4) < 3*π/4 := by
  rw [show 3*π/4 = π-π/4 by ring,sin_pi_sub,sin_pi_div_four]
  have hh : √2 < 1.5 := by rw [Real.sqrt_lt (by norm_num)] <;> norm_num
  linarith only [hh,pi_gt_three]

theorem angle_exists :
    ∃ θ ∈ Ioo (π-0.868) (3*π/4), 3*sin θ = θ := by
  let f (u : ℝ) := 3*sin u - u
  have hp : π-0.868 ≤ 3*π/4 := by linarith only [pi_lt_d4]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨θ,hθ,h⟩ := intermediate_value_Ioo' hp hc.continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨sub_neg.mpr higher_angle,sub_pos.mpr lower_angle.1⟩)
  exact ⟨θ,hθ,sub_eq_zero.mp h⟩

def cutoff := angle_exists.choose
def ratio := (1-cos cutoff)/2

theorem cutoff_eq : 3*sin cutoff = cutoff := angle_exists.choose_spec.2

theorem cutoff_mem : cutoff ∈ Ioo 0 π :=
  ⟨lt_trans (by linarith only [pi_gt_three] : 0 < π-0.868) angle_exists.choose_spec.1.1,
    lt_trans angle_exists.choose_spec.1.2 (by linarith only [pi_pos])⟩

theorem cutoff_unique (ht : θ ∈ Ioo 0 π) (h : 3*sin θ = θ) : θ = cutoff := by
  rcases lt_trichotomy θ cutoff with h'|h'|h'
  · exact False.elim (h.le.not_gt (smaller_angle (Ioo_subset_Ioc_self cutoff_mem)
      cutoff_eq.ge ht.1 h'))
  · exact h'
  exact False.elim (cutoff_eq.le.not_gt (smaller_angle (Ioo_subset_Ioc_self ht)
    h.ge cutoff_mem.1 h'))

theorem ratio_range : 0.82 < ratio ∧ ratio < 1 := by
  have hu : π-0.868 < cutoff := angle_exists.choose_spec.1.1
  have hh := cos_lt_cos_of_nonneg_of_le_pi (by linarith only [pi_gt_three])
    cutoff_mem.2.le hu
  have he := cos_lt_cos_of_nonneg_of_le_pi cutoff_mem.1.le le_rfl cutoff_mem.2
  rw [cos_pi] at he
  unfold ratio
  constructor <;> linarith only [he,hh,lower_angle.2]

theorem cutoff_time (C : Arc) : C.elapsed cutoff < C.period/4 := by
  have hu : cutoff < 3*π/4 := angle_exists.choose_spec.1.2
  rw [half_period,elapsed_pi,elapsed]
  linarith only [mul_lt_mul_of_pos_left hu (div_pos C.axis C.speed),
    congrArg (fun x => C.a/C.l*x) cutoff_eq]

end ThreeBody.Sundman.Arc
