module

public import ThreeBody.EscapeNewton

/-! # The energy and angular momentum in the centered physical frame -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

lemma reduced_mass (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) :
    M.m₁*M.m₁/M.total = M.m₁/3 := by
  rw [Masses.total,h₂,h₃]
  have := M.h₁
  field_simp
  ring

lemma relative_eq_thirds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (Q W : Bodies V) :
    M.relative Q W = M.m₁/3 * (⟪Q.2.1-Q.1,W.2.1-W.1⟫ + ⟪Q.2.2-Q.2.1,W.2.2-W.2.1⟫ +
      ⟪Q.2.2-Q.1,W.2.2-W.1⟫) := by
  rw [Masses.relative,h₂,h₃,reduced_mass h₂ h₃]
  ring

lemma kinetic_eq (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hb : 0 < b) (u v : ℂ) :
    M.spread (assemble b u v)/2 = M.m₁*b^2*(‖u‖^2/4 + ‖v‖^2/3) := by
  rw [Masses.spread,relative_eq_thirds h₂ h₃,base_eq,minus_eq,plus_eq]
  simp only [real_inner_self_eq_norm_sq,norm_smul_of_nonneg hb.le,mul_pow,norm_sub_sq_real,
    norm_add_sq_real,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  ring

lemma binding_eq (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (ha : 0 < a) (x y : ℂ) :
    M.binding (assemble a x y) = M.G*M.m₁^2/a *
      (‖x‖⁻¹ + ‖y - (1/2:ℝ) • x‖⁻¹ + ‖y + (1/2:ℝ) • x‖⁻¹) := by
  rw [Masses.binding,h₂,h₃,base_eq,minus_eq,plus_eq]
  simp only [norm_smul_of_nonneg ha.le,div_eq_mul_inv,mul_inv]
  ring

lemma Jacobi.actual_energy (J : Jacobi δ e x u y v) (A : Scale M e E a b k)
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (t : ℝ) :
    M.energyOf (recover a k x y t) (recover b k u v t) = E := by
  rw [recover,recover,Masses.energyOf,kinetic_eq h₂ h₃ A.speed,binding_eq h₂ h₃ A.length,
    A.square,← A.energy,← J.energy (k*t)]
  ring

lemma determinant_pair (x u r z : ℂ) :
    ⟪x,r⟫*⟪u,z⟫ - ⟪u,r⟫*⟪x,z⟫ = cross x u * cross r z := by
  simp only [complex_dot,cross]
  ring

lemma angular_eq_thirds (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (Q V : Bodies ℂ) (r z : ℂ) :
    M.angular Q V r z = M.m₁/3 * cross r z *
      (cross (Q.2.1-Q.1) (V.2.1-V.1) + cross (Q.2.2-Q.2.1) (V.2.2-V.2.1) +
        cross (Q.2.2-Q.1) (V.2.2-V.1)) := by
  simp only [Masses.angular,relative_eq_thirds h₂ h₃,components,Real.inner_apply,← inner_sub_left]
  linear_combination M.m₁/3 * determinant_pair (Q.2.1-Q.1) (V.2.1-V.1) r z +
    M.m₁/3 * determinant_pair (Q.2.2-Q.2.1) (V.2.2-V.2.1) r z +
    M.m₁/3 * determinant_pair (Q.2.2-Q.1) (V.2.2-V.1) r z

lemma angular_sum (x u y v : ℂ) :
    cross x u + cross (y - (1/2:ℝ) • x) (v - (1/2:ℝ) • u) +
    cross (y + (1/2:ℝ) • x) (v + (1/2:ℝ) • u) =
      3 * (cross x u/2 + 2/3 * cross y v) := by
  simp only [cross,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  ring

lemma Jacobi.no_rotation (J : Jacobi δ e x u y v) (a b k : ℝ)
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (t : ℝ) (r z : ℂ) :
    M.angular (recover a k x y t) (recover b k u v t) r z = 0 := by
  rw [recover,recover,angular_eq_thirds h₂ h₃,base_eq,base_eq,minus_eq,minus_eq,plus_eq,plus_eq,
    cross_scale,cross_scale,cross_scale,← mul_add,← mul_add,angular_sum,J.angular]
  ring

end ThreeBody.Release.Escape
