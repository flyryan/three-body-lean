module

public import ThreeBody.FreeTimer
public import ThreeBody.BindingGap

/-! # Comparing mass factors with Theorem 2.1 of Tsygvintsev, arXiv:2211.02512 -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open ThreeBody.Sundman
variable {M : Masses} {a b c h : ℝ}

namespace TimeFactors

def scale (a b : ℝ) := √((a+b)/(a*b))
def term (a b : ℝ) := (a*b)*√(a*b)/√(a+b)
def sigma (M : Masses) := term M.m₁ M.m₂+term M.m₂ M.m₃+term M.m₁ M.m₃

lemma scale_pos (ha : 0 < a) (hb : 0 < b) : 0 < scale a b := by
  unfold scale
  positivity

lemma scale_eq (ha : 0 < a) (hb : 0 < b) :
    scale a b ^ 2 = a⁻¹+b⁻¹ := by
  rw [scale,sq_sqrt (by positivity)]
  field_simp
  exact add_comm _ _

lemma across (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    scale a b = scale b c ↔ a = c := by
  rw [← sq_eq_sq₀ (scale_pos ha hb).le (scale_pos hb hc).le,scale_eq ha hb,
    scale_eq hb hc,add_comm b⁻¹,add_left_inj,inv_inj]

lemma helper (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a*b/c * scale a b ^ 2 = (a+b)/c := by
  rw [scale,sq_sqrt (by positivity)]
  field_simp

lemma term_eq (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a*b/c / scale a b = term a b / c := by
  rw [scale,sqrt_div (by positivity),term]
  field_simp

theorem norm_eq (M : Masses) :
    M.m₁*M.m₂/M.total*scale M.m₁ M.m₂^2 +
      M.m₂*M.m₃/M.total*scale M.m₂ M.m₃^2 +
      M.m₁*M.m₃/M.total*scale M.m₁ M.m₃^2 = 2 := by
  rw [helper M.h₁ M.h₂ M.total_pos,helper M.h₂ M.h₃ M.total_pos,
    helper M.h₁ M.h₃ M.total_pos,← add_div,← add_div,div_eq_iff M.total_pos.ne']
  unfold Masses.total
  ring

theorem factor_eq (M : Masses) :
    M.m₁*M.m₂/M.total/scale M.m₁ M.m₂ +
      M.m₂*M.m₃/M.total/scale M.m₂ M.m₃ +
      M.m₁*M.m₃/M.total/scale M.m₁ M.m₃ = sigma M / M.total := by
  rw [term_eq M.h₁ M.h₂ M.total_pos,term_eq M.h₂ M.h₃ M.total_pos,
    term_eq M.h₁ M.h₃ M.total_pos,← add_div,← add_div,sigma]

lemma ratio (M : Masses) : M.G*M.total * (sigma M/M.total*√2) = M.G*√2*sigma M := by
  have ht := M.total_pos
  field_simp

theorem nonstrict (M : Masses) : kappa M ≤ M.G*√2*sigma M := by
  have hw := weighted (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
    (div_pos (mul_pos M.h₂ M.h₃) M.total_pos) (div_pos (mul_pos M.h₁ M.h₃) M.total_pos)
    (scale_pos M.h₁ M.h₂) (scale_pos M.h₂ M.h₃) (scale_pos M.h₁ M.h₃)
  rw [norm_eq,factor_eq] at hw
  rw [kappa,mul_assoc (M.G*M.total),← ratio]
  exact mul_le_mul_of_nonneg_left hw (mul_pos M.grav M.total_pos).le

theorem only_equal (h : M.G*√2*sigma M ≤ kappa M) :
    M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  rw [kappa,mul_assoc (M.G*M.total),← ratio] at h
  have hw := le_of_mul_le_mul_left h (mul_pos M.grav M.total_pos)
  rw [← factor_eq,← norm_eq M] at hw
  obtain ⟨h₁,h₂⟩ := weighted_rigid (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
    (div_pos (mul_pos M.h₂ M.h₃) M.total_pos) (div_pos (mul_pos M.h₁ M.h₃) M.total_pos)
    (scale_pos M.h₁ M.h₂) (scale_pos M.h₂ M.h₃) (scale_pos M.h₁ M.h₃) hw
  have ha := (across M.h₁ M.h₂ M.h₃).mp h₁
  have hb := (across M.h₂ M.h₃ M.h₁).mp (by rw [h₂,scale,scale,add_comm M.m₃,mul_comm M.m₃])
  exact ⟨hb.symm,hb.trans ha⟩

lemma same_weight {p q r x : ℝ} (hp : 0 < p+q+r) (hx : 0 < x) :
    (p/x+q/x+r/x)*√(p*x^2+q*x^2+r*x^2) = (p+q+r)*√(p+q+r) := by
  rw [← add_div,← add_div,← add_mul,← add_mul,sqrt_mul hp.le,sqrt_sq hx.le]
  field_simp

theorem sharp (M : Masses) : kappa M = M.G*√2*sigma M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  refine ⟨fun h => only_equal h.ge,?_⟩
  rintro ⟨ha,hb⟩
  rw [kappa,mul_assoc (M.G*M.total),← ratio,← factor_eq,← norm_eq M]
  congr 1
  have hw := Sundman.weight_pos M
  unfold weight at hw ⊢
  have h₁ := (across M.h₁ M.h₂ M.h₃).mpr (ha.trans hb)
  have h₂ : scale M.m₁ M.m₃ = scale M.m₂ M.m₃ := by rw [ha]
  rw [h₁,h₂]
  exact (same_weight hw (scale_pos M.h₂ M.h₃)).symm

end TimeFactors

end ThreeBody.Release
