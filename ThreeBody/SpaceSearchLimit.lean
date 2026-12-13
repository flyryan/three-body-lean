module

public import ThreeBody.SpaceSearchSound

/-! # The rational tests converge to the exact strict inequalities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Search

variable {v : ℝ → Sphere} {a : ℕ → Sphere} {T : ℝ}
  {o : Oracle} {b : Box} {ε : ℚ}

variable {l r z : ℚ} {N : ℕ}

lemma noise_limit : Tendsto (fun k => (noise k:ℝ)) atTop (𝓝 0) := by
  simp only [noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma Accurate.time_limit (H : Accurate o a T) :
    Tendsto (fun k => (o.time k:ℝ)) atTop (𝓝 T) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ noise_limit
  intro k
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact H.time k

lemma extra_limit (l r : ℚ) (N : ℕ) :
    Tendsto (fun k => ((Box.mk l r N k).extra:ℝ)) atTop (𝓝 0) := by
  simp only [cast_extra]
  simpa only [mul_zero] using noise_limit.const_mul (2*(N:ℝ))

lemma radius_limit (l r : ℚ) (N : ℕ) :
    Tendsto (fun k => ((Box.mk l r N k).radius:ℝ)) atTop (𝓝 (stateRadius l r N)) := by
  simp only [cast_radius]
  simpa only [add_zero] using (extra_limit l r N).const_add (stateRadius l r N)

lemma Accurate.value_limit (H : Accurate o a T) (hz : |(z:ℝ)| ≤ 1) :
    Tendsto (fun k => lift (value o ⟨l,r,N,k⟩ z)) atTop (𝓝 (partialState a z N)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (extra_limit l r N)
  intro k
  rw [norm_sub_rev]
  exact (H.onBox ⟨l,r,N,k⟩).prefix hz

lemma Accurate.residual_limit (H : Accurate o a T) (hz : |(z:ℝ)| ≤ 1) :
    Tendsto (fun k => (residual o ⟨l,r,N,k⟩ z:ℝ)) atTop
      (𝓝 (timeResidual T (partialState a z N))) := by
  have h := H.value_limit (l := l) (r := r) (N := N) hz
  have hu := continuous_snd.continuousAt.tendsto.comp h
  have hx := continuous_fst.continuousAt.tendsto.comp hu
  have hh := continuous_snd.continuousAt.tendsto.comp hu
  simp only [cast_residual]
  exact hx.sub (H.time_limit.mul hh)

lemma Accurate.high_limit (H : Accurate o a T) (hq : edgeBound l r < 1) (N : ℕ) :
    Tendsto (fun k => (high o ⟨l,r,N,k⟩:ℝ)) atTop (𝓝 (midState a l r N).2.2) := by
  have hm : |((Box.mk l r N 0).mid:ℝ)| ≤ 1 := by
    rw [cast_mid]
    exact (midArg_le l r).trans hq.le
  have h := H.value_limit (l := l) (r := r) (N := N) hm
  rw [cast_mid] at h
  simp only [cast_high]
  exact continuous_snd.continuousAt.tendsto.comp
    (continuous_snd.continuousAt.tendsto.comp h)

lemma Accurate.margin_limit (H : Accurate o a T) (l r : ℚ) (N : ℕ) :
    Tendsto (fun k => (margin o ⟨l,r,N,k⟩:ℝ)) atTop
      (𝓝 ((1+|T|)*seriesRemainder (edgeBound l r) N)) := by
  simp only [cast_margin,cast_tail]
  simpa only [add_zero] using ((H.time_limit.abs.const_add 1).mul
    ((extra_limit l r N).const_add (seriesRemainder (edgeBound l r) N))).add noise_limit

end Search

end ThreeBody.Space
