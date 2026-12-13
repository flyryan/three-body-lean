module

public import ThreeBody.SpatialCost
public import ThreeBody.SpaceTightChain

/-! # Rational logarithm bounds for the twenty-step tail comparison -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Steps
variable {M : Masses} {e s t u : ℝ} {z : ℝ → Phase} {v w : ℝ → Sphere}
  {A B : Sphere} {N j m p : ℕ} {angles : ℕ → ℝ} {Y : ℕ → Sphere}

/-- Two small arguments suffice for log 2 and log 3 without
an expensive expansion near 1. -/
lemma binary_ternary_logs :
    0.6931471805598 < Real.log 2 ∧ Real.log 2 < 0.6931471805601 ∧
    1.0986122886678 < Real.log 3 ∧ Real.log 3 < 1.0986122886684 := by
  have h₁ := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(1:ℝ)/3| < 1) 28)
  have h₂ := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(1:ℝ)/4| < 1) 23)
  rw [show (1:ℝ)-1/3=2/3 by norm_num,Real.log_div (by norm_num) (by norm_num)] at h₁
  rw [show (1:ℝ)-1/4=3/2^2 by norm_num,Real.log_div (by norm_num) (by norm_num),
    Real.log_pow] at h₂
  norm_num [Finset.sum_range_succ] at h₁ h₂
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

lemma argument_twenty : |targetArg 20| = 1-1/1743392201 := by
  norm_num [targetArg]

lemma gap_log_twenty :
    Real.log (1-|targetArg 20|) =
      Real.log 2 - (20*Real.log 3 + Real.log (1+1/3486784401)) := by
  rw [argument_twenty,show (1:ℝ)-(1-1/1743392201)=2/(3^20*(1+1/3486784401)) by norm_num,
    Real.log_div (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  norm_num

lemma clock_log_twenty (N : ℕ) :
    seriesRemainder |targetArg 20| N < (1/2:ℝ)^80 ↔
    79 * Real.log 2 + 21 * Real.log 3 + Real.log (1+1/3486784401) <
      N * (-Real.log (1-1/1743392201)) := by
  have hq : 0 < |targetArg 20| := by rw [argument_twenty]; norm_num
  have hg := sub_pos.mpr (target_inside 20)
  rw [seriesRemainder,← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_div (by positivity) hg.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,gap_log_twenty,Real.log_pow,
    Real.log_div (by norm_num) (by norm_num),Real.log_one,argument_twenty]
  push_cast
  constructor <;> intro h <;> linarith only [h]

end Steps

end ThreeBody.Space
