module

public import ThreeBody.EscapeUnits
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Ordinary Newton accelerations for all three labeled bodies -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

def recover (a k : ℝ) (x y : ℝ → ℂ) (t : ℝ) := assemble a (x (k*t)) (y (k*t))

lemma recover_deriv {u v : ℂ} (a : ℝ) (hx : HasDerivAt x u (k*t))
    (hy : HasDerivAt y v (k*t)) : HasDerivAt (recover a k x y) (assemble (a*k) u v) t := by
  have hk : HasDerivAt (fun z : ℝ => k*z) k t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul k
  have h₁ := ((hx.const_smul (-1/2:ℝ)).sub (hy.const_smul (1/3:ℝ))).const_smul a
  have h₂ := ((hx.const_smul (1/2:ℝ)).sub (hy.const_smul (1/3:ℝ))).const_smul a
  have h₃ := ((hy.const_smul (2/3:ℝ)).const_smul a)
  have h := HasDerivAt.scomp t (HasDerivAt.prodMk h₁ (HasDerivAt.prodMk h₂ h₃)) hk
  change HasDerivAt (recover a k x y) (k • assemble a u v) t at h
  rw [mul_comm]
  simpa only [assemble,mul_smul,Prod.smul_mk] using h

lemma assembled_accel (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (ha : 0 < a)
    (x y : ℂ) :
    M.accel (assemble a x y) = assemble (M.G*M.m₁*(a^2)⁻¹)
      ((-2:ℝ) • pull x + (pull (y - (1/2:ℝ) • x) - pull (y + (1/2:ℝ) • x)))
      ((-3/2:ℝ) • (pull (y - (1/2:ℝ) • x) + pull (y + (1/2:ℝ) • x))) := by
  rw [Masses.accel,h₂,h₃,base_eq,minus_eq,plus_eq,
    pull_scale ha,pull_scale ha,pull_scale ha]
  unfold assemble
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> module

namespace Jacobi
variable (J : Jacobi δ e x u y v) (A : Scale M e E a b k)
include J A

lemma velocity (t : ℝ) : HasDerivAt (recover a k x y) (recover b k u v t) t := by
  have h := recover_deriv (k := k) (t := t) a (J.dx _) (J.dy _)
  rw [A.drift] at h
  exact h

lemma newton (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (t : ℝ) :
    HasDerivAt (recover b k u v) (M.accel (recover a k x y t)) t := by
  have h := recover_deriv (k := k) (t := t) b (J.du _) (J.dv _)
  rw [A.force] at h
  rw [recover,assembled_accel h₂ h₃ A.length]
  exact h

end Jacobi

end ThreeBody.Release.Escape
