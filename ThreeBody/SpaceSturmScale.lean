module

public import ThreeBody.SpaceSturmQuery

/-! # Positive normalization of signed polynomial remainders. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

variable {p q : ℝ[X]} {a b : ℝ}

lemma rescale_divisor (hb : b≠0) (p q : ℝ[X]) :
    p % (C b*q) = p % q := by
  have h : C b*q*C ((C b*q).leadingCoeff)⁻¹ = q*C q.leadingCoeff⁻¹ := by
    rw [leadingCoeff_mul,leadingCoeff_C,mul_inv, map_mul]
    calc
      _ = C b*C b⁻¹ * (q*C q.leadingCoeff⁻¹) := by ring
      _ = _ := by rw [←map_mul,mul_inv_cancel₀ hb,map_one,one_mul]
  rw [mod_def,h,←mod_def]

lemma rescale_numerator (ha : a≠0) (p q : ℝ[X]) :
    (C a*p)%q=C a*(p%q) := by
  rw [←rescale_divisor ha _ q,mul_mod_mul_left]

lemma difference_zero_left (q : ℝ[X]) : difference 0 q=0 := by
  simp [difference,chain,adjacent,score]

lemma high_scale (ha : 0<a) (p : ℝ[X]) : high (C a*p)=high p := by
  rw [high_mul,high,leadingCoeff_C,sign_pos ha,one_mul]

lemma low_scale (ha : 0<a) (p : ℝ[X]) : low (C a*p)=low p := by
  rw [low,mul_comp,C_comp,high_scale ha]
  rfl

/-- Normalizing the leading magnitude at each step cannot change the result. -/
theorem difference_scale (p q : ℝ[X]) (ha : 0<a) (hb : 0<b) :
    difference (C a*p) (C b*q)=difference p q := by
  induction p,q using Polynomial.sturmSeq.induct generalizing a b with
  | case1 q => simp [difference_zero_left]
  | case2 p q hp ih =>
    by_cases hq : q=0
    · simp [hq,difference_zero]
    have h₀ := mul_ne_zero (C_ne_zero.mpr ha.ne') hp
    have h₁ := mul_ne_zero (C_ne_zero.mpr hb.ne') hq
    rw [difference_step h₀ h₁,difference_step hp hq,high_scale ha,high_scale hb,
      low_scale ha,low_scale hb,rescale_divisor hb.ne',←mul_neg,rescale_numerator ha.ne',ih hb ha]

end ThreeBody.Space.RootSigns
