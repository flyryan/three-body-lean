module

public import ThreeBody.RefinedLaunch

/-! # Certifying whole intervals of real changes in the starting velocity -/
@[expose] public section
noncomputable section
open Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Round Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {b : E} {T a : ℝ}

lemma Round.gain_scale (Q V : Bodies E) (a : ℝ) :
    gain Q (a • V) = a*gain Q V := by
  rw [gain_distances,gain_distances]
  simp only [r12,r23,r13,leftGap,rightGap,Prod.smul_fst,Prod.smul_snd,← smul_sub,
    real_inner_smul_right]
  ring

namespace Masses
variable (M : Masses)

lemma scale_inward (Q V : Bodies E) (a : ℝ) : M.inward Q (a • V) = a*M.inward Q V := by
  simp only [inward,relative,Prod.smul_fst,Prod.smul_snd,← smul_sub,real_inner_smul_right]
  ring

lemma scale_spread (V : Bodies E) (a : ℝ) : M.spread (a • V) = a^2*M.spread V := by
  simp only [spread,relative,Prod.smul_fst,Prod.smul_snd,← smul_sub,
    real_inner_smul_left,real_inner_smul_right]
  ring

lemma scale_ratio (Q V : Bodies E) {a : ℝ} (ha : a ≠ 0) :
    M.ratio Q (a • V) = M.ratio Q V := by
  rw [ratio,shapeRate,gain_scale,M.scale_inward,
    show M.factor*(a*gain Q V) = a*(M.factor*gain Q V) by ring,mul_div_assoc,
    show M.light*(1-score Q)*(a*M.inward Q V) = a*(M.light*(1-score Q)*M.inward Q V)
      by ring]
  exact mul_div_mul_left _ _ ha

lemma scale_energy_mono (Q V : Bodies E) {a b : ℝ} (hab : a^2 ≤ b^2) :
    M.energyOf Q (a • V) ≤ M.energyOf Q (b • V) := by
  have hk : 0 ≤ M.spread V := by
    obtain ⟨F,h⟩ := M.exists_euler
    rw [M.spread_eq h]
    positivity
  rw [energyOf,energyOf,M.scale_spread,M.scale_spread]
  linarith only [mul_le_mul_of_nonneg_right hab hk]

lemma scale_mono (Q : Bodies E) {V W : Bodies E} (h : M.energyOf Q V ≤ M.energyOf Q W) :
    M.shapeScale Q V ≤ M.shapeScale Q W := by
  unfold shapeScale
  exact add_le_add le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by norm_num)) (sqrt_nonneg _)) (kappa_pos M).le))

end Masses

/-- A failed shape-speed test at one positive multiple excludes all
smaller positive multiples. The sign of shape change handles nonpositive ones. -/
theorem exclude_below (hq : triangle Q) (hn : ¬Uniform.equilateral Q)
    (hd : 0 < M.inward Q V) (hg : 0 < Round.gain Q V)
    (hh : M.shapeScale Q V-1 < demand (score Q) (M.ratio Q V)) (ha : a ≤ 1) :
    ¬Collapse M Q b T (a • V) := by
  intro H
  have h : 0 < a := by
    have hp := H.shape_test hq hn
    rw [gain_scale] at hp
    exact pos_of_mul_pos_left hp hg.le
  have hd' : 0 < M.inward Q (a • V) := by rw [M.scale_inward]; exact mul_pos h hd
  have hb := H.demand_test hq hn hd'
  rw [M.scale_ratio Q V h.ne'] at hb
  have he := M.scale_energy_mono Q V (pow_le_pow_left₀ h.le ha 2)
  rw [one_smul] at he
  exact hh.not_ge (hb.trans (sub_le_sub_right (M.scale_mono Q he) _))

/-- Once the nonnegative-energy inward-speed exclusion triggers on a
nonequilateral triangle, no larger multiple can reach triple collision. -/
theorem exclude_above (hq : triangle Q) (hn : ¬Uniform.equilateral Q)
    (he : 0 ≤ M.energyOf Q V)
    (hd : M.inward Q V^2 ≤ 2*M.energyOf Q V*M.spread Q+2*kappa M*√(M.spread Q))
    (ha : 1 ≤ a) : ¬EventuallyCollides M Q (a • V) := by
  have h₂ := pow_le_pow_left₀ zero_le_one ha 2
  have he' := M.scale_energy_mono Q V h₂
  rw [one_smul] at he'
  apply exclude_boundary (he.trans he') hn
  have hi := Sundman.size_pos M (ordinary_triangle M hq)
  have hu := mul_le_mul_of_nonneg_right (minimum M (ordinary_triangle M hq))
    (sqrt_nonneg (M.spread Q))
  rw [mul_assoc,mul_self_sqrt hi.le] at hu
  rw [M.scale_inward,mul_pow,Masses.energyOf,M.scale_spread]
  unfold Masses.energyOf at hd
  have hh := mul_le_mul_of_nonneg_left hd (sq_nonneg a)
  have hk := mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by simpa using h₂) (sub_nonneg.mpr hu)
  linarith only [hh,hk]

end ThreeBody
