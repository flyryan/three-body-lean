module

public import ThreeBody.EscapeOpenSpeed

/-! # The two limiting vectors in the physical center-of-mass frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace Projection
open Lift
variable {P : Start} {x u y v : ℂ}

def FastGood (d r : ℝ) (z : Lift.Phase) : Prop :=
  ∃ x u y v : ℝ → ℂ, Jacobi d (Lift.energy z) x u y v ∧
    x 0 = Lift.base z ∧ u 0 = velocity z ∧ y 0 = outer z ∧ v 0 = Lift.speed z ∧
    (∀ t, r ≤ ‖x t‖ ∧ r ≤ ‖y t - (1/2:ℝ) • x t‖ ∧ r ≤ ‖y t + (1/2:ℝ) • x t‖) ∧
    (∃ V : ℂ, 0 < V.im ∧ Tendsto v atTop (𝓝 V)) ∧
    (∃ W : ℂ, 0 < W.im ∧ Tendsto v atBot (𝓝 W))

lemma third_velocity {u v : ℝ → ℂ} {l : Filter ℝ} (hb : 0 < b)
    (hk : Tendsto (fun t => k*t) l l)
    (hv : ∃ V : ℂ, 0 < V.im ∧ Tendsto v l (𝓝 V)) :
    ∃ V : ℂ, 0 < V.im ∧ Tendsto (fun t => (recover b k u v t).2.2) l (𝓝 V) := by
  obtain ⟨V,hp,hh⟩ := hv
  refine ⟨b • ((2/3:ℝ) • V),?_,((hh.comp hk).const_smul (2/3:ℝ)).const_smul b⟩
  simp only [Complex.smul_im,smul_eq_mul]
  positivity

lemma flight {e : ℝ} {x u y v : ℝ → ℂ} (A : Scale M e E a b k)
    (G : Physical M E ε (recover a k x y) (recover b k u v))
    (hf : ∃ V : ℂ, 0 < V.im ∧ Tendsto v atTop (𝓝 V))
    (hp : ∃ W : ℂ, 0 < W.im ∧ Tendsto v atBot (𝓝 W)) :
    Ballistic (recover a k x y) (recover b k u v) atTop ∧
    Ballistic (recover a k x y) (recover b k u v) atBot := by
  have hd (t : ℝ) : HasDerivAt (fun t => (recover a k x y t).2.2)
      (recover b k u v t).2.2 t := (G.dq t).snd.snd
  obtain ⟨V,hV,h₁⟩ := third_velocity (u := u) A.speed A.future hf
  obtain ⟨W,hW,h₂⟩ := third_velocity (u := u) A.speed A.past hp
  exact ⟨⟨V,hV,h₁,average_forward hd h₁⟩,⟨W,hW,h₂,average_past hd h₂⟩⟩

lemma fast_give (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hd : AngularBound d ε) (A : Scale M (Lift.energy z) E a b k) (H : FastGood d r z) :
    FastRealized M E ε (a*r) (point a b z) := by
  obtain ⟨x,u,y,v,J,hx,hu,hy,hv,hc,hf,hp⟩ := H
  have G := J.physical_at A h₂ h₃ hE hd
  refine ⟨recover a k x y,recover b k u v,?_,?_,G,?_,flight A G hf hp⟩
  · rw [recover,mul_zero,hx,hy]
    rfl
  · rw [recover,mul_zero,hu,hv]
    rfl
  · intro t
    obtain ⟨h₁,h₂',h₃'⟩ := hc (k*t)
    simp only [recover,base_eq,minus_eq,plus_eq,norm_smul_of_nonneg A.length.le]
    exact ⟨mul_le_mul_of_nonneg_left h₁ A.length.le,mul_le_mul_of_nonneg_left h₂' A.length.le,
      mul_le_mul_of_nonneg_left h₃' A.length.le⟩

end Projection

end ThreeBody.Release.Escape
