module

public import VelocityTriangle.Facing

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

namespace Facing

variable {d r:ℝ}

lemma net_scale (a c:ℝ) (p:0<s) (x:Chart) :
    net a c (s • x)=(s^2)⁻¹ • net a c x := by
  have m:far (s • x)=s * far x := by simp [far];ring
  have k:near (s • x)=s * near x := by simp [near];ring
  have v:fall (s • x)=(s^3)⁻¹ * fall x := by
    rw [fall,fall,m,k,along_scale p,along_scale p,mul_add]
  have g:farX (s • x)=(s^2)⁻¹ * farX x := by
    rw [farX,farX,m,along_scale p];field_simp
  have l:nearX (s • x)=(s^2)⁻¹ * nearX x := by
    rw [nearX,nearX,k,along_scale p];field_simp
  have e:c/(4*(s*x 2)^2)=(s^2)⁻¹*(c/(4*x 2^2)) := by
    rw [mul_pow,div_eq_mul_inv,div_eq_mul_inv, mul_inv, mul_inv,mul_inv]
    ring
  funext i
  fin_cases i <;> simp only [net,g,l,v,Pi.smul_apply,smul_eq_mul,e] <;>
    simp <;> field_simp

lemma smooth_net (a c:ℝ) (x:0<d) (y:0<r) :
    ContDiffAt ℝ 2 (net a c) (triangle d r) := by
  let u:=triangle d r
  have i:0<u 2:=x
  have j:0<u 3:=y
  have e:ContDiffAt ℝ 2 far u:=by unfold far;fun_prop
  have f:ContDiffAt ℝ 2 near u:=by unfold near;fun_prop
  have k:ContDiffAt ℝ 2 farX u:=e.mul (smooth_along j e)
  have l:ContDiffAt ℝ 2 nearX u:=f.mul (smooth_along j f)
  have w:ContDiffAt ℝ 2 fall u:=(smooth_along j e).add (smooth_along j f)
  change ContDiffAt ℝ 2 _ u
  rw [contDiffAt_pi]
  intro t
  fin_cases t <;> simp [net] <;> fun_prop (disch:=positivity)

end Facing

end VelocityTriangle
