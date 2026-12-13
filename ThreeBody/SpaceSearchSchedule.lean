module

public import ThreeBody.SpaceSearchHalve

/-! # Joint convergence of the truncation and rational input errors -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {l r z : ℚ}

/-- One concrete order-to-precision schedule. -/
def bits (n : ℕ) := 8*n + 32

def budgetBox (l r : ℚ) (n : ℕ) : Box := ⟨l,r,n,bits n⟩

lemma bits_limit : Tendsto bits atTop atTop :=
  tendsto_atTop_mono (f := id) (fun n => by simp [bits]; omega) tendsto_id

lemma budget_noise : Tendsto (fun n => (noise (bits n):ℝ)) atTop (𝓝 0) :=
  noise_limit.comp bits_limit

lemma budget_extra (l r : ℚ) :
    Tendsto (fun n => ((budgetBox l r n).extra:ℝ)) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  simp only [pow_one,mul_zero] at ht
  simp only [cast_extra,budgetBox,noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold bits; omega))
    (by positivity)) (by norm_num)

lemma budget_radius (hq : edgeBound l r < 1) :
    Tendsto (fun n => ((budgetBox l r n).radius:ℝ)) atTop (𝓝 (stateVariation l r)) := by
  simp only [cast_radius]
  simpa only [add_zero,budgetBox] using (stateRadius_tendsto hq).add (budget_extra l r)

lemma Accurate.budget_margin (H : Accurate o a T) (hq : edgeBound l r < 1) :
    Tendsto (fun n => (margin o (budgetBox l r n):ℝ)) atTop (𝓝 0) := by
  have ht := (H.time_limit.comp bits_limit).abs.const_add 1
  have he := (seriesRemainder_tendsto (edge_nonneg l r) hq).add (budget_extra l r)
  simp only [cast_margin,cast_tail]
  simpa only [add_zero,mul_zero,budgetBox,Function.comp_def] using (ht.mul he).add budget_noise

lemma Accurate.budget_value (H : Accurate o a T) (D : DiskData v a)
    (hq : edgeBound l r < 1) (hz : |(z:ℝ)| ≤ edgeBound l r) :
    Tendsto (fun n => lift (value o (budgetBox l r n) z)) atTop (𝓝 (v z)) := by
  have he := (seriesRemainder_tendsto (edge_nonneg l r) hq).add (budget_extra l r)
  rw [add_zero] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) he
  rw [norm_sub_rev]
  exact (H.onBox (budgetBox l r n)).at_argument D hq hz |>.trans_eq (by rw [cast_tail]; rfl)

lemma Accurate.budget_residual (H : Accurate o a T) (D : DiskData v a)
    (hq : edgeBound l r < 1) (hz : |(z:ℝ)| ≤ edgeBound l r) :
    Tendsto (fun n => (residual o (budgetBox l r n) z:ℝ)) atTop
      (𝓝 (timeResidual T (v z))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (H.budget_margin hq)
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact (H.onBox _).clock D hq hz

lemma Accurate.budget_high (H : Accurate o a T) (D : DiskData v a) (hq : edgeBound l r < 1) :
    Tendsto (fun n => (high o (budgetBox l r n):ℝ)) atTop (𝓝 (v (midArg l r)).2.2) := by
  have hz : |(((l+r)/2:ℚ):ℝ)| ≤ edgeBound l r := by
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
    exact midArg_le l r
  have ht := H.budget_value D hq hz
  simp only [Rat.cast_div,Rat.cast_add,Rat.cast_ofNat] at ht
  simp only [cast_high]
  exact continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp ht)

end Search

end ThreeBody.Space
