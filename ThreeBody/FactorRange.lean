module

public import ThreeBody.TimeComparison

/-! # The improvement in the energy-only bound is less than a factor of square root two -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Sundman
variable {M : Masses} {a b c h : ℝ}

namespace TimeFactors

lemma term_strict (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    term a b < a*b*√((a*b+b*c+a*c)/(a+b+c)) := by
  have he : a*b/(a+b) < (a*b+b*c+a*c)/(a+b+c) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_pos hc (show 0 < a^2 + a*b + b^2 by positivity)]
  rw [term,mul_div_assoc,← sqrt_div (by positivity)]
  exact mul_lt_mul_of_pos_left (sqrt_lt_sqrt (by positivity) he) (mul_pos ha hb)

theorem range (M : Masses) : sigma M < M.total*Sundman.weight M*√(Sundman.weight M) := by
  have hw : Sundman.weight M = (M.m₁*M.m₂ + M.m₂*M.m₃ + M.m₁*M.m₃)/M.total := by
    unfold Sundman.weight
    rw [← add_div,← add_div]
  have ha := term_strict M.h₁ M.h₂ M.h₃
  have hb := term_strict M.h₂ M.h₃ M.h₁
  have hc := term_strict M.h₁ M.h₃ M.h₂
  have hb' : term M.m₂ M.m₃ < M.m₂*M.m₃*√(Sundman.weight M) := by
    rw [hw,Masses.total]
    convert! hb using 4 <;> ring
  have hc' : term M.m₁ M.m₃ < M.m₁*M.m₃*√(Sundman.weight M) := by
    rw [hw,Masses.total]
    convert! hc using 4 <;> ring
  have ha' : term M.m₁ M.m₂ < M.m₁*M.m₂*√(Sundman.weight M) := by rw [hw];exact ha
  have he : M.total*Sundman.weight M = M.m₁*M.m₂ + M.m₂*M.m₃ + M.m₁*M.m₃ := by
    rw [hw,mul_div_cancel₀ _ M.total_pos.ne']
  rw [he,sigma,add_mul,add_mul]
  exact add_lt_add (add_lt_add ha' hb') hc'

end TimeFactors

theorem span_range (M : Masses) (hh : 0 < h) : tsygvintsev M h < √2*spanBound M h := by
  rw [tsygvintsev,spanBound,kappa,← mul_div_assoc]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hp := M.grav
  linarith only [mul_lt_mul_of_pos_left (TimeFactors.range M)
    (by positivity : 0 < π*M.G*√2)]

end ThreeBody.Release
