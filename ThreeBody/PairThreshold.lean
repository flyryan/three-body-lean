module

public import ThreeBody.PairBand

/-! # The equal-distance locus for an asymmetric pair -/
@[expose] public section
noncomputable section
open Real Set
open scoped RealInnerProductSpace
namespace ThreeBody.Axis
open Round ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E}

def normal (M : Masses) := 6*(M.m₂+M.m₃)/√12
def threshold (M : Masses) (a : ℝ) := band (M.m₂-M.m₃) a / normal M

lemma normal_pos (M : Masses) : 0 < normal M :=
  div_pos (mul_pos (by norm_num) (add_pos M.h₂ M.h₃)) (by positivity)

theorem normalized (M : Masses) (hq : triangle Q) :
    offset M Q * normal M =
      (3*(M.m₂+M.m₃)*(d12 Q/sumSq Q-d13 Q/sumSq Q)+
        (M.m₂-M.m₃)*(3*(d23 Q/sumSq Q)))/√(score Q) := by
  have hz := (score_range hq).1
  have hm := add_pos M.h₂ M.h₃
  have hs := sum_pos hq
  rw [offset,shear_formula M hq,normal,sqrt_div hz.le]
  field_simp
  ring

lemma threshold_anti (M : Masses) : AntitoneOn (threshold M) (Ioc 0 1) :=
  fun _ ha _ hb hab => div_le_div_of_nonneg_right
    (band_anti (M.m₂-M.m₃) ha hb hab) (normal_pos M).le

lemma threshold_one (M : Masses) : threshold M 1 = target M := by
  have hm := add_pos M.h₂ M.h₃
  rw [threshold,band_one,normal,target,sqrt_div (by norm_num),sqrt_one]
  field_simp
  ring

theorem threshold_contact (M : Masses) (hq : triangle Q) (hs : d12 Q ≤ d13 Q) :
    offset M Q ≤ threshold M (score Q) := by
  have he := (side_error hq).2.1
  have hb := band_bound (M.m₂-M.m₃)
    (show (3*(d23 Q/sumSq Q)-1)^2 ≤ 1-score Q by linarith only [he])
  have hd := sub_nonpos.mpr (div_le_div_of_nonneg_right hs (sum_pos hq).le)
  rw [threshold,le_div_iff₀ (normal_pos M),normalized M hq,band]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (add_pos M.h₂ M.h₃).le) hd)).trans hb

theorem torque_pos (M : Masses) (hq : triangle Q) (hs : d13 Q < d12 Q) :
    0 < torque M Q := by
  have ht := div_pos (mul_pos M.grav M.h₁) (add_pos M.h₂ M.h₃)
  obtain ⟨_,_,hh⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hr : ‖Q.2.2-Q.1‖ < ‖Q.2.1-Q.1‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hs
  apply mul_pos _ (sqrt_pos.mpr (positive M hq))
  apply mul_pos ht
  apply sub_pos.mpr
  simpa only [one_div] using one_div_lt_one_div_of_lt (pow_pos hh 3)
    (pow_lt_pow_left₀ hr hh.le (by decide : 3 ≠ 0))

/-- The comparison point need only dominate the offset at an equal-distance
configuration. It can be negative even for unequal masses. -/
theorem above_threshold {a : ℝ} (ha : a ∈ Ioc 0 1) (hq : triangle Q) (hs : a ≤ score Q)
    (ho : threshold M a < offset M Q) : 0 < torque M Q := by
  apply torque_pos M hq
  apply lt_of_not_ge
  intro h
  exact ho.not_ge ((threshold_contact M hq h).trans
    (threshold_anti M ha (score_range hq) hs))

end ThreeBody.Axis
