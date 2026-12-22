module

public import LineGauge.Launch

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Scale
variable {u : ℝ} {m X Y Z T : List4} {s : Data}

lemma relative (e : 0<u) (i j : Label) :
    rel (u • X) (u • Y) i j=rel X Y i j := by
  simp only [rel,Pi.smul_apply,smul_eq_mul,← mul_sub]
  exact mul_div_mul_left _ _ e.ne'

lemma weight (e : 0<u) (i j : Label) :
    Strait.pull ((u^3) • m) (u • X) i j=u*Strait.pull m X i j := by
  simp only [Strait.pull,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos e,
    mul_inv_rev,mul_pow]
  have z:=e.ne'
  linear_combination (u*(X j-X i)*m j*(|X j-X i|⁻¹)^3)*mul_inv_cancel₀ (pow_ne_zero 3 z)

lemma move (e : 0<u) (f : Probe) (i : Label) :
    response ((u^3) • m) (u • X) (u • Y) (u • Z) f i =
      u*response m X Y Z f i := by
  simp only [response,mean,weight e,relative e,Finset.mul_sum,mul_assoc]

lemma change (r : Trace m X Y Z s) (e : 0<u) :
    Trace ((u^3) • m) (u • X) (u • Y) (u • Z) s := by
  refine ⟨⟨?_,?_⟩,r.normalized,r.entry,r.first,r.nonzero,r.series⟩
  · rw [bracket_scale₁,bracket_scale₂,bracket_scale₃]
    exact mul_ne_zero e.ne' (mul_ne_zero e.ne' (mul_ne_zero e.ne' r.independent))
  intro f i
  rw [move e,move e,← mul_sub,r.read]
  simp only [mix,Pi.smul_apply,smul_eq_mul]
  ring

lemma shrink (h : Spans m X T) (e : 0<u) :
    Spans ((u^3) • m) (u • X) T := by
  intro d v
  obtain ⟨p,Z,s,t⟩:=h (d/u) (div_ne_zero v e.ne')
  refine ⟨p,u • Z,s,?_⟩
  have a:=change t e
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ e.ne',mul_comm u p,← smul_smul] at a
  exact a

lemma direction (h : Spans m X Y) {a b : ℝ} (e : b≠0)
    (g : Y=a • X+b • T) : Spans m X T := by
  intro d v
  obtain ⟨p,Z,s,t⟩:=h (d/b) (div_ne_zero v e)
  refine ⟨p+(d/b)*a,Z,s,?_⟩
  rw [g,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ e,← add_assoc,←add_smul] at t
  exact t
end Scale

end
end LineGauge
