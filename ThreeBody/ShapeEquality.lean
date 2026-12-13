module

public import ThreeBody.Equilateral
public import ThreeBody.NegativeLaunch

/-! # Rigidity of the minimum of potential times size -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody.Sundman

lemma tangent_eq {w x s : ℝ} (hw : 0 < w) (hx : 0 < x) (hs : 0 < s)
    (he : 2*s^3*(w/x) ≤ 3*w*s^2 - w*x^2) : x = s := by
  rw [← mul_div_assoc,div_le_iff₀ hx] at he
  by_contra hn
  have hh := mul_pos (mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)))
    (show 0 < x+2*s by positivity)
  linarith only [he,hh]

lemma weighted_eq {p b c x y z : ℝ} (hp : 0 < p) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : (p/x+b/y+c/z)*√(p*x^2+b*y^2+c*z^2) ≤ (p+b+c)*√(p+b+c)) :
    x = y ∧ y = z := by
  let w := p+b+c
  let i := p*x^2+b*y^2+c*z^2
  let s := √i/√w
  have hw : 0 < w := by unfold w; positivity
  have hi : 0 < i := by unfold i; positivity
  have hs : 0 < s := by unfold s; positivity
  have h : w*s^2 = i := by
    unfold s
    rw [div_pow,sq_sqrt hi.le,sq_sqrt hw.le]
    field_simp
  have hu : (p/x+b/y+c/z)*s ≤ w := by
    rw [show s = √i/√w from rfl,← mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr hw)]
    exact he
  have hd := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*s^2 by positivity)
  unfold w i at h
  unfold w at hd
  have hu' := tangent hp hx hs
  have hv' := tangent hb hy hs
  have hw' := tangent hc hz hs
  have h₁ := tangent_eq hp hx hs (by linarith only [hd,h,hv',hw'])
  have h₂ := tangent_eq hb hy hs (by linarith only [hd,h,hu',hw'])
  have h₃ := tangent_eq hc hz hs (by linarith only [hd,h,hu',hv'])
  exact ⟨h₁.trans h₂.symm,h₂.trans h₃.symm⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q : Bodies E}

theorem minimum_iff (M : Masses) (h : ordinary Q) :
    M.binding Q * √(M.spread Q) ≤ kappa M ↔ Uniform.equilateral Q := by
  refine ⟨fun he => ?_,fun hq => (at_equilateral M h hq).symm.le⟩
  obtain ⟨ha,hb,hc⟩ := lengths h
  rw [binding_eq,mul_assoc,kappa,mul_assoc (M.G*M.total)] at he
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,weight] at he
  have hh := weighted_eq (div_pos (mul_pos M.h₁ M.h₂) M.total_pos)
    (div_pos (mul_pos M.h₂ M.h₃) M.total_pos) (div_pos (mul_pos M.h₁ M.h₃) M.total_pos)
    ha hb hc (le_of_mul_le_mul_left he (mul_pos M.grav M.total_pos))
  simp only [Uniform.equilateral,Uniform.d12,Uniform.d23,Uniform.d13,hh.1,hh.2,and_self]

theorem frame_minimum (M : Masses) {F : Gaps} (hf : M.Represents F)
    {p q : E} (h : F.frame.Regular p q) :
    kappa M ≤ F.frame.V p q * √(‖p‖^2+‖q‖^2) := by
  let X := M.place F 0 (p,q)
  have hr : ordinary X := by
    unfold ordinary X Masses.place
    rw [(M.attach_gaps _ _ _).1,(M.attach_gaps _ _ _).2]
    exact (F.regular_iff p q).mpr h
  have hh := minimum M hr
  rw [M.binding_eq hf,M.spread_eq hf,show F.project X = (p,q) from M.project_place _ _ _] at hh
  exact hh

end ThreeBody.Sundman
