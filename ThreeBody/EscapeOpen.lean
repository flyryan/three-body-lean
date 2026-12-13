module

public import ThreeBody.EscapeOpenSurface

/-! # A relatively open set of physical initial conditions with one common clearance -/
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

def Good (d r : ℝ) (z : Lift.Phase) : Prop :=
  ∃ x u y v : ℝ → ℂ, Jacobi d (Lift.energy z) x u y v ∧
    x 0 = Lift.base z ∧ u 0 = velocity z ∧ y 0 = outer z ∧ v 0 = Lift.speed z ∧
    ∀ t, r ≤ ‖x t‖ ∧ r ≤ ‖y t - (1/2:ℝ) • x t‖ ∧ r ≤ ‖y t + (1/2:ℝ) • x t‖

def AngularBound (d ε : ℝ) : Prop :=
  ∀ {x y : ℂ}, CloseToCircle d x y →
    ‖shape x y‖ = 1 ∧ ∃ p ∈ circle, InnerProductGeometry.angle (shape x y) p < ε

lemma give (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hd : AngularBound d ε) (A : Scale M (Lift.energy z) E a b k) (H : Good d r z) :
    Realized M E ε (a*r) (point a b z) := by
  obtain ⟨x,u,y,v,J,hx,hu,hy,hv,hc⟩ := H
  refine ⟨recover a k x y,recover b k u v,?_,?_,J.physical_at A h₂ h₃ hE hd,?_⟩
  · rw [recover,mul_zero,hx,hy]
    rfl
  · rw [recover,mul_zero,hu,hv]
    rfl
  · intro t
    obtain ⟨h₁,h₂',h₃'⟩ := hc (k*t)
    simp only [recover,base_eq,minus_eq,plus_eq,norm_smul_of_nonneg A.length.le]
    exact ⟨mul_le_mul_of_nonneg_left h₁ A.length.le,mul_le_mul_of_nonneg_left h₂' A.length.le,
      mul_le_mul_of_nonneg_left h₃' A.length.le⟩

lemma neighborhood (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hd : AngularBound d ε) (A : Scale M (Lift.energy p) E a b k)
    (hr : 0 < (root p).re) (hs : Lift.spin p = 0) (hf : defect p = 1)
    (H : ∀ᶠ z in 𝓝 p, Lift.spin z = 0 → defect z = 1 → Good d r z) :
    point a b p ∈ surface M E ∧
      ∀ᶠ P in 𝓝 (point a b p), P ∈ surface M E → Realized M E ε (a*r) P := by
  have h₀ := give h₂ h₃ hE hd A (H.self_of_nhds hs hf)
  refine ⟨h₀.on_surface,?_⟩
  obtain ⟨hu,hv⟩ := decode_near A.length A.speed hr hf
  filter_upwards [hv,hu.eventually H] with P hx hp hP
  obtain ⟨h₁,h₂',h₃',he⟩ := back h₂ h₃ A hx hP
  have B : Scale M (Lift.energy (decode a b P)) E a b k := by rw [h₃']; exact A
  exact he ▸ give h₂ h₃ hE hd B (hp h₁ h₂')

end Projection

/-- Fixed gravity, common mass, prescribed energy and one shared physical
floor. Openness is relative to the full centered zero-spin energy surface. -/
theorem open_family (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hε : 0 < ε) (H : LocalFamily) : OpenFamily M E ε := by
  obtain ⟨d,hd,hangle⟩ := near_circle ε hε
  obtain ⟨p,r,hr,hu,hs,hf,he,hg⟩ := H d hd
  obtain ⟨a,b,k,A⟩ := rescale M he hE
  obtain ⟨h₀,hh⟩ := Projection.neighborhood (r := r) (d := d) (ε := ε)
    h₂ h₃ hE hangle A hu hs hf hg
  obtain ⟨O,hO,hop,hm⟩ := mem_nhds_iff.mp hh
  exact ⟨a*r,mul_pos A.length hr,O,hop,⟨_,hm,h₀⟩,fun _ h => hO h.1 h.2⟩

end ThreeBody.Release.Escape
