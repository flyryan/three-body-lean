module

public import ThreeBody.ClassicalFall

/-! # The least gravitational binding energy at a fixed size -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)
variable {M : Masses} {F : Gaps} {T a t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

namespace Sundman

/-- The mass weights in the centered moment of inertia sum to this value. -/
def weight (M : Masses) :=
  M.m₁*M.m₂/M.total + M.m₂*M.m₃/M.total + M.m₁*M.m₃/M.total

def kappa (M : Masses) := M.G*M.total*(weight M)*Real.sqrt (weight M)

theorem weight_pos (M : Masses) : 0 < weight M := by
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.total_pos
  unfold weight
  positivity

theorem kappa_pos (M : Masses) : 0 < kappa M := by
  have := M.grav
  have := M.total_pos
  have := weight_pos M
  unfold kappa
  positivity

lemma tangent {w x s : ℝ} (hw : 0 < w) (hx : 0 < x) (hs : 0 < s) :
    3*w*s^2 - w*x^2 ≤ 2*s^3*(w/x) := by
  rw [← mul_div_assoc, le_div_iff₀ hx]
  linarith only [mul_nonneg (mul_nonneg hw.le (sq_nonneg (x-s)))
    (show 0 ≤ x+2*s by positivity)]

theorem weighted {p b c x y z : ℝ} (hp : 0 < p) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (p+b+c) * Real.sqrt (p+b+c) ≤
      (p/x+b/y+c/z)*Real.sqrt (p*x^2+b*y^2+c*z^2) := by
  let w := p+b+c
  let i := p*x^2+b*y^2+c*z^2
  let s := Real.sqrt i / Real.sqrt w
  have hw : 0 < w := by unfold w; positivity
  have hi : 0 < i := by unfold i; positivity
  have hs : 0 < s := by unfold s; positivity
  have h : w*s^2 = i := by
    rw [show s = Real.sqrt i / Real.sqrt w from rfl,
      div_pow,Real.sq_sqrt hi.le,Real.sq_sqrt hw.le]
    field_simp
  have h' : w ≤ (p/x+b/y+c/z)*s := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*s^2 by positivity)
    unfold w i at h
    unfold w
    linarith only [h,tangent hp hx hs,tangent hb hy hs,tangent hc hz hs]
  have hh := mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg w)
  rw [mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hw).ne'] at hh
  exact hh

omit [InnerProductSpace ℝ E] in
lemma binding_eq (M : Masses) (Q : Bodies E) :
    M.binding Q = M.G*M.total * (M.m₁*M.m₂/M.total/‖Q.2.1-Q.1‖ +
      M.m₂*M.m₃/M.total/‖Q.2.2-Q.2.1‖ + M.m₁*M.m₃/M.total/‖Q.2.2-Q.1‖) := by
  have h := M.total_pos.ne'
  unfold Masses.binding
  simp only [mul_add,← mul_div_assoc,← mul_assoc]
  field_simp

theorem minimum (M : Masses) (h : ordinary Q) :
    kappa M ≤ M.binding Q * Real.sqrt (M.spread Q) := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  rw [binding_eq,mul_assoc,kappa,mul_assoc (M.G*M.total)]
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,weight]
  exact mul_le_mul_of_nonneg_left
    (weighted (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
      (div_pos (mul_pos M.h₂ M.h₃) M.total_pos) (div_pos (mul_pos M.h₁ M.h₃) M.total_pos)
      ha hb hc) (mul_pos M.grav M.total_pos).le

theorem at_equilateral (M : Masses) (h : ordinary Q) (he : Uniform.equilateral Q) :
    kappa M = M.binding Q * Real.sqrt (M.spread Q) := by
  obtain ⟨ha,hb,hc⟩ := lengths h
  unfold Uniform.equilateral Uniform.d12 Uniform.d23 Uniform.d13 at he
  have h₁ : ‖Q.2.1-Q.1‖ = ‖Q.2.2-Q.2.1‖ := by nlinarith only [he.1,ha,hb]
  have h₂ : ‖Q.2.2-Q.2.1‖ = ‖Q.2.2-Q.1‖ := by nlinarith only [he.2,hb,hc]
  rw [binding_eq]
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,h₁,h₂,
    ← add_mul,← add_div]
  have hh : weight M = (M.m₁*M.m₂+M.m₂*M.m₃+M.m₁*M.m₃)/M.total := by
    simp only [weight,←add_div]
  rw [←hh]
  rw [Real.sqrt_mul (weight_pos M).le,Real.sqrt_sq hc.le,kappa]
  field_simp

end Sundman

end ThreeBody
