module

public import ThreeBody.SpaceFlyoutSlopeApproach

/-! # Jacobi angular momentum in the physical mass convention -/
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

/-- The physical center-of-mass angular momentum vector. -/
def total (M : Masses) (P Z : Triple3) :=
  innerMass M • spin P Z + outerMass M • moment (Flyout.offset M P) (Flyout.offset M Z)

lemma dot_moment (x y v w : E) :
    ⟪moment x y,moment v w⟫ = ⟪x,v⟫*⟪y,w⟫-⟪x,w⟫*⟪y,v⟫ := by
  simp [moment,dot3]
  ring

lemma projected (M : Masses) (b c d u : ℝ) :
    M.m₁*M.m₂/M.total * (b + right M*c)*(d + right M*u) +
      M.m₂*M.m₃/M.total * c*u +
      M.m₁*M.m₃/M.total * (b + -left M*c)*(d + -left M*u) =
      innerMass M*c*u + outerMass M*b*d := by
  have hm := M.total_pos
  have hr := add_pos M.h₂ M.h₃
  unfold innerMass outerMass left right
  field_simp
  rw [Masses.total]
  ring

lemma projected_pair (M : Masses) (P Z : Triple3) (v w : E) :
    M.relative (components P v) (components Z w) =
      innerMass M*⟪pair P,v⟫*⟪pair Z,w⟫ +
      outerMass M*⟪Flyout.offset M P,v⟫*⟪Flyout.offset M Z,w⟫ := by
  have hf (P : Triple3) (x : E) :
      ⟪P.2.1,x⟫-⟪P.1,x⟫ = -(⟪Flyout.offset M P,x⟫+right M*⟪pair P,x⟫) := by
    rw [←inner_sub_left,←neg_sub P.1,inner_neg_left,Flyout.first M,
      inner_add_left,real_inner_smul_left]
  have hg (P : Triple3) (x : E) :
      ⟪P.2.2,x⟫-⟪P.1,x⟫ = -(⟪Flyout.offset M P,x⟫+ -left M*⟪pair P,x⟫) := by
    rw [←inner_sub_left,←neg_sub P.1,inner_neg_left,Flyout.second M,
      inner_add_left,real_inner_smul_left]
  have hh (P : Triple3) (x : E) :
      ⟪P.2.2,x⟫-⟪P.2.1,x⟫ = ⟪pair P,x⟫ := (inner_sub_left _ _ _).symm
  simp only [Masses.relative,components,Real.inner_apply,hf,hg,hh]
  linear_combination projected M ⟪Flyout.offset M P,v⟫ ⟪pair P,v⟫
    ⟪Flyout.offset M Z,w⟫ ⟪pair Z,w⟫

lemma angular_vector (M : Masses) (P Z : Triple3) (v w : E) :
    M.angular P Z v w = ⟪total M P Z,moment v w⟫ := by
  rw [Masses.angular,projected_pair,projected_pair,total,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,spin,dot_moment,dot_moment]
  ring

end Inclined

end Shooting
end Tidal

end ThreeBody.Space
