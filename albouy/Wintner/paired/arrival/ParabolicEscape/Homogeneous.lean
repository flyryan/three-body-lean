module

public import ParabolicEscape.System

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix

theorem invCube_scale (p:0<s) (u v w:ℝ) :
    invCube (s*u) (s*v) (s*w) = (s^3)⁻¹ * invCube u v w := by
  unfold invCube
  rw [show (s*u)^2+(s*v)^2+(s*w)^2=s^2*(u^2+v^2+w^2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq p.le,mul_pow,mul_inv]

lemma along_scale (p:0<s) (u:ℝ) :
    along (s*u) (s • x) = (s^3)⁻¹ * along u x := invCube_scale p _ _ _

theorem regular_scale (a b c:ℝ) (p:0<s) (x:Chart) :
    regular a b c (s • x)=(s^2)⁻¹ • regular a b c x := by
  have u:near (s • x)=s * near x := by simp [near,mul_sub]
  have v:far (s • x)=s * far x := by rw [far,far,u,mul_sub];rfl
  have w:along 0 (s • x)=(s^3)⁻¹ * along 0 x := by simpa using along_scale (x:=x) p 0
  have l:left (s • x)=(s^2)⁻¹ * left x := by
    rw [left,left,u,along_scale p]
    field_simp
  have r:right (s • x)=(s^2)⁻¹ * right x := by
    rw [right,right,v,along_scale p]
    field_simp
  have g:down a b c (s • x)=(s^3)⁻¹ * down a b c x := by
    rw [down,down,u,v,w,along_scale p,along_scale p]
    ring
  funext i
  fin_cases i <;> simp [regular,l,r,g] <;> field_simp

end ParabolicEscape
