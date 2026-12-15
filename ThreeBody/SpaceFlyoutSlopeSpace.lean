module

public import ThreeBody.SpaceFlyoutSlopeMiss

/-! # Genuinely spatial near encounters at any signed energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Shooting
open BoundedPair (Tail Outcome lengthAt clearance Opening angularCost)
open Detection (innerRadius rho positive_gravity)
open Flyout (innerMass outerMass inner_pos outer_pos left_pos right_pos)
open Ejection (separation jacobi radialSpeed)
open RadialPhase (Leg Frequency Clock lenz vector reaction response pairing)
open Scattering (Decay Tracks fixed limited integrate)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k l h : ℝ}
variable {z : ℝ → Phase} {α : ℝ → ℝ} {Zf : ℝ → ℝ → Phase} {Vf : ℝ → Triple3}
namespace Inclined
open BoundedPair (binding binding_pos)
open Flyout (left right)
open Tilt (base normal axis base_norm normal_norm axis_norm oblique)
variable {p q : ℝ} {K H W : E} {ξ : ℂ} {τ : ℂ → E} {F : ℂ → ℝ}

/-- Signed volume of the pair displacement, the outsider displacement,
and the outsider's relative velocity. A nonzero value excludes motion
in a fixed plane, even after translations and constant boosts. -/
def volume (M : Masses) (P Z : Triple3) :=
  ⟪moment (pair P) (Flyout.offset M P),Flyout.offset M Z⟫

def pole : E := !₂[0,0,1]

lemma pole_norm : ‖pole‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [norm3,pole]

namespace Layout
variable (A : Layout M)

lemma pole_bias (ht : |s| ≤ 1/100) : A.Bias ((A.b*s) • pole) := by
  constructor
  · rw [real_inner_smul_right,show ⟪axis,pole⟫ = 0 by simp [axis,pole,dot3],mul_zero]
  rw [norm_smul,pole_norm,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos A.hb]
  exact (mul_le_mul_of_nonneg_left ht A.hb.le).trans (by apply le_of_eq;ring)

lemma volume_eq (p : ℝ) (H : E) (ξ : ℂ) :
    volume M A.points (A.launch p H ξ) = A.a*A.R*(4/5)*H 2 := by
  rw [volume,A.x0,A.y0,A.v0]
  simp [moment,base,axis,dot3]
  left
  ring

/-- A prescribed fraction of the basic speed may point out of the
initial plane. Both signs, and arbitrarily small nonzero tilts, work. -/
theorem tilt (he : -(A.budget/2) ≤ e) (hs : |s| ≤ 1/100) :
    ∃ p ξ D f, Shot A p ((A.b*s) • pole) ξ D f ∧
      M.energyOf A.points (A.launch p ((A.b*s) • pole) ξ) = e ∧
      volume M A.points (A.launch p ((A.b*s) • pole) ξ) = A.a*A.R*(4/5)*A.b*s := by
  obtain ⟨p,ξ,D,f,g,h⟩ := A.tuned (τ:=fun _ => (A.b*s) • pole) he continuous_const
    (fun _ _ => A.pole_bias hs)
  exact ⟨p,ξ,D,f,g,h,by rw [A.volume_eq];simp [pole];ring⟩

end Layout

/-- For any positive masses and gravity and any real centered energy,
a nonplanar launch, arbitrarily far out, with a pair that repeatedly
approaches arbitrarily closely but never meets at finite future time. -/
theorem spatial (M : Masses) (e h : ℝ) :
    ∃ (A : Layout M) (p : ℝ) (H : E) (ξ : ℂ) (D : Set ℝ) (f : ℝ → Triple3),
      Shot A p H ξ D f ∧ h ≤ A.d ∧
      M.energyOf A.points (A.launch p H ξ) = e ∧
      0 < volume M A.points (A.launch p H ξ) := by
  obtain ⟨A,he,hd,_⟩ := Layout.prepare_all M e 0 h
  obtain ⟨p,ξ,D,f,g,hp,ht⟩ := A.tilt he (by norm_num : |(1:ℝ)/100| ≤ 1/100)
  refine ⟨_,_,_,_,_,_,g,hd,hp,?_⟩
  rw [ht]
  have ha := A.ha
  have hb := A.hb
  have hR := A.hR
  positivity

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
