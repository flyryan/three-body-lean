module

public import ThreeBody.SpaceFlyoutCoulombSecant

/-! # The first torque correction depends on the midpoint of the pair -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
/-- The derivative of the leading tidal torque in the exterior variable. -/
def tangent (M : Masses) (W B x : E) : E :=
  (3*M.G*M.m₁*⟪W,x⟫/‖W‖^5) • moment x B +
    (3*M.G*M.m₁*⟪B,x⟫/‖W‖^5-15*M.G*M.m₁*⟪W,x⟫*⟪W,B⟫/‖W‖^7) • moment x W

lemma tangent_rate (M : Masses) (hw : 0 < ‖W‖)
    (hu : U+L=(2:ℝ) • B) (hc : moment x U = moment x B) :
    HasDerivAt (fun s : ℝ => torque M x (W+s • U) (W+s • L))
      (tangent M W B x) 0 := by
  have hd := (((edges_rate hw hu).const_mul (M.G*M.m₁)).mul
    (projection_rate hu W x)).smul (twist_rate hc W)
  convert! hd using 1
  simp only [Pi.mul_apply,zero_smul,add_zero,Average.same hw,inner_add_left,inner_zero_left]
  unfold tangent
  congr 1 <;> congr 1 <;> ring

lemma both_neg (M : Masses) (x y w : E) :
    torque M x (-y) (-w) = torque M x y w := by
  rw [torque,torque,norm_neg,norm_neg,←neg_add,inner_neg_left,mul_neg,
    show moment x (-y) = -moment x y by simpa using Average.area_right x y (-1),
    neg_smul,smul_neg,neg_neg]

def bias (M : Masses) := (Flyout.right M-Flyout.left M)/2

def tilted (M : Masses) (W B x : E) := tangent M W (B+bias M • x) x

def perturb (M : Masses) (B x : E) : Edges :=
  (0,-(B+Flyout.right M • x),-(B-Flyout.left M • x))

lemma kernel_rate (M : Masses) (B x : E) (hw : 0 < ‖W‖) :
    HasDerivAt (fun s : ℝ => kernel M ((x,-W,-W)+s • perturb M B x))
      (tilted M W B x) 0 := by
  have ha : (B+Flyout.right M • x)+(B-Flyout.left M • x) =
      (2:ℝ) • (B+bias M • x) := by
    unfold bias
    module
  have hb : moment x (B+Flyout.right M • x) = moment x (B+bias M • x) := by
    ext i
    fin_cases i <;> simp [moment] <;> ring
  have h := tangent_rate M hw ha hb
  simpa only [kernel,perturb,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_zero,add_zero,smul_neg,←neg_add,both_neg,tilted] using h

lemma tilted_cont (M : Masses) (W B : E) : Continuous (tilted M W B) := by
  have h (g : E → E) (hg : Continuous g) :
      Continuous (fun x => moment x (g x)) :=
    Average.cross_cont.comp (continuous_id.prodMk hg)
  have h₁ := h (fun x => B+bias M • x) (by fun_prop)
  have h₂ := h (fun _ => W) continuous_const
  unfold tilted tangent
  apply Continuous.add
  · exact Continuous.smul (f:=fun x => 3*M.G*M.m₁*⟪W,x⟫/‖W‖^5) (by fun_prop) h₁
  exact Continuous.smul (f:=fun x => 3*M.G*M.m₁*⟪B+bias M • x,x⟫/‖W‖^5-
    15*M.G*M.m₁*⟪W,x⟫*⟪W,B+bias M • x⟫/‖W‖^7) (by fun_prop) h₂

end Tidal.LongRange

end ThreeBody.Space
