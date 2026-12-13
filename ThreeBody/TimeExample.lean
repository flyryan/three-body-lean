module

public import ThreeBody.LineByEnergy
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # A reduction of more than 29.1 percent for masses 1, 1 and one thousandth -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Sundman
variable {M : Masses} {a b c h : ℝ}

namespace LightThird
open TimeFactors

def masses : Masses := ⟨1,1,1/1000,1,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem coefficient : kappa masses = (501/500)*√(334/667) := by
  norm_num [kappa,weight,Masses.total,masses]

theorem former : masses.G*√2*sigma masses = 1+√(2/1001)/500 := by
  have hh : term 1 (1/1000) = (1/1000)*√(1/1001) := by
    rw [term,one_mul, mul_div_assoc,← sqrt_div (by norm_num)]
    norm_num
  change 1 * √2 * (term 1 1 + term 1 (1/1000) + term 1 (1/1000)) = _
  rw [hh,show term 1 1 = 1/√2 by norm_num [term]]
  rw [show √(2/1001) = √2*√(1/1001) by rw [← sqrt_mul (by positivity)];norm_num]
  have hp : 0 < √2 := by positivity
  field_simp
  ring

theorem time : spanBound masses 1 ∈ Ioo (222755/100000) (222756/100000) := by
  have hl : 7090518/10000000 < kappa masses := by
    rw [coefficient]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  have hu : kappa masses < 7090520/10000000 := by
    rw [coefficient]
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow,sq_sqrt (by norm_num)]
    norm_num
  rw [spanBound,sqrt_one,mul_one,div_one]
  constructor
  · linarith only [mul_lt_mul_of_pos_left hl pi_pos,pi_gt_d6]
  linarith only [mul_lt_mul_of_pos_left hu pi_pos,pi_lt_d6]

theorem previous : tsygvintsev masses 1 ∈ Ioo (314187/100000) (314188/100000) := by
  rw [tsygvintsev,former,sqrt_one,mul_one,div_one]
  have hl : (44699:ℝ)/1000000 < √(2/1001) := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hu : √(2/1001) < (44700:ℝ)/1000000 := by
    rw [sqrt_lt (by norm_num) (by norm_num)]
    norm_num
  constructor
  · linarith only [pi_gt_d6,hl,mul_lt_mul_of_pos_left hl pi_pos,
      mul_lt_mul_of_pos_right pi_gt_d6 (by norm_num : (0:ℝ)<44699/1000000)]
  linarith only [pi_lt_d6,hu,mul_lt_mul_of_pos_left hu pi_pos,
    mul_lt_mul_of_pos_right pi_lt_d6 (by norm_num : (0:ℝ)<44700/1000000)]

theorem reduction : 1000*spanBound masses 1 < 709*tsygvintsev masses 1 := by
  linarith only [time.2,previous.1]

end LightThird

end ThreeBody.Release
