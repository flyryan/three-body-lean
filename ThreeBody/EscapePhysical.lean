module

public import ThreeBody.EscapeFar

/-! # A full physical solution at an arbitrary prescribed negative energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {δ ε E e a b k t : ℝ} {x u y v : ℝ → ℂ}

/-- Reconstruction at a specified scale. The inequality on the normalized
Jacobi vectors is only used for the geometric conclusion. -/
theorem Jacobi.physical_at (J : Jacobi δ e x u y v) (A : Scale M e E a b k)
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hδ : ∀ {r z : ℂ}, CloseToCircle δ r z →
      ‖shape r z‖ = 1 ∧ ∃ p ∈ circle, InnerProductGeometry.angle (shape r z) p < ε) :
    Physical M E ε (recover a k x y) (recover b k u v) := by
  obtain ⟨ht,hs⟩ := J.start A.length k
  obtain ⟨hf₁,hf₂⟩ := J.recedes (k := k) A.length (J.future.comp A.future)
  obtain ⟨hp₁,hp₂⟩ := J.recedes (k := k) A.length (J.past.comp A.past)
  have hc (t : ℝ) : ‖bodyShape (recover a k x y t)‖ = 1 ∧
      ∃ p ∈ circle, InnerProductGeometry.angle (bodyShape (recover a k x y t)) p < ε := by
    rw [recover,assembled_shape A.length]
    exact hδ (J.close _)
  exact ⟨h₂,h₃,hE,J.ordinary A.length k,J.velocity A,J.newton A h₂ h₃,
    fun _ => centered h₂ h₃ _ _ _,fun _ => centered h₂ h₃ _ _ _,
    J.actual_energy A h₂ h₃,J.no_rotation a b k h₂ h₃,ht,hs,
    fun t => (hc t).1, fun t => (hc t).2,J.fixed_pair A.length k,hf₁,hf₂,hp₁,hp₂⟩

/-- Produce an ordinary, centered, zero-angular-momentum motion of the
three labeled equal masses for every common mass, gravity and negative energy.
The premise is an existence statement about two unscaled relative vectors. -/
theorem physical {M : Masses} {E ε : ℝ}
    (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0) (hε : 0 < ε)
    (H : ∀ δ : ℝ, 0 < δ → ∃ (e : ℝ) (x u y v : ℝ → ℂ), Jacobi δ e x u y v) :
    ∃ q w : ℝ → Bodies ℂ, Physical M E ε q w := by
  obtain ⟨δ,hδ,hangle⟩ := near_circle ε hε
  obtain ⟨e,x,u,y,v,J⟩ := H δ hδ
  obtain ⟨a,b,k,A⟩ := rescale M J.neg hE
  exact ⟨_,_,J.physical_at A h₂ h₃ hE hangle⟩

end ThreeBody.Release.Escape
