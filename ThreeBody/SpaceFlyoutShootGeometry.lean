module

public import ThreeBody.SpaceFlyoutShootCone

/-! # Quantitative orientation and the sign of the torque -/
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
namespace Tilt

variable {p q : ℝ} {speed : ℝ → ℝ}

/-- These direction cones are separated from the parallel and
perpendicular configurations. Both margins survive passage to a limit. -/
lemma oblique (hr : 0 < r) (hs : 0 < s)
    (hx : ‖x - r • base‖ ≤ r/8) (hy : ‖y - s • axis‖ ≤ s/32) :
    2/5*r*s < ⟪x,y⟫ ∧ 3/5*r*s < moment x y 2 := by
  have he : ‖r • base‖ = r := by rw [norm_smul_of_nonneg hr.le,base_norm,mul_one]
  have hf : ‖y‖ ≤ 33/32*s := by
    have hh := norm_le_norm_sub_add y (s • axis)
    rw [norm_smul_of_nonneg hs.le,axis_norm] at hh
    linarith only [hh,hy]
  have h₁ : ‖x - r • base‖ * ‖y‖ ≤ r/8 * (33/32*s) :=
    mul_le_mul hx hf (norm_nonneg _) (by positivity)
  have h₂ : ‖r • base‖ * ‖y - s • axis‖ ≤ r*(s/32) := by
    rw [he]; exact mul_le_mul_of_nonneg_left hy hr.le
  have hpos := mul_pos hr hs
  constructor
  · have h := (abs_le.mp ((abs_real_inner_le_norm _ _).trans h₁)).1
    have g := (abs_le.mp ((abs_real_inner_le_norm _ _).trans h₂)).1
    rw [inner_sub_left] at h
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
      show ⟪base,axis⟫ = 3/5 by norm_num [base,axis,dot3]] at g
    rw [real_inner_smul_left] at h
    nlinarith only [h,g,hpos]
  have h := (abs_le.mp ((component _ 2).trans ((moment_le _ _).trans h₁))).1
  have g := (abs_le.mp ((component _ 2).trans ((moment_le _ _).trans h₂))).1
  have heq : moment (x-r • base) y 2 + moment (r • base) (y-s • axis) 2 =
      moment x y 2 - 4/5*r*s := by
    simp [moment,base,axis];ring
  linarith only [h,g,hpos,heq]

lemma torque_identity (P : Triple3) :
    moment (pair P) (Bounds.field mass P) 2 =
      moment (pair P) (Flyout.offset mass P) 2 *
      ((‖P.2.2-P.1‖^3)⁻¹ - (‖P.2.1-P.1‖^3)⁻¹) := by
  simp [Bounds.field,Flyout.offset,Flyout.right,mass,pair,moment,pull]
  ring

lemma nearer (h : 0 < ⟪pair P,Flyout.offset mass P⟫) :
    ‖P.2.2-P.1‖ < ‖P.2.1-P.1‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [norm_sub_rev P.2.2,norm_sub_rev P.2.1,Flyout.first mass,Flyout.second mass,
    norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (pair P) (Flyout.offset mass P),norm_smul,norm_smul]
  have hl : Flyout.left mass = 1/2 := by norm_num [Flyout.left,mass]
  have hr : Flyout.right mass = 1/2 := by norm_num [Flyout.right,mass]
  norm_num [hl,hr]
  linarith only [h]

lemma torque_sign (hs : 0 < separation P)
    (hx : 0 < ⟪pair P,Flyout.offset mass P⟫)
    (hy : 0 < moment (pair P) (Flyout.offset mass P) 2) :
    0 < moment (pair P) (Bounds.field mass P) 2 := by
  rw [torque_identity]
  refine mul_pos hy (sub_pos.mpr ?_)
  rw [←one_div,←one_div]
  exact one_div_lt_one_div_of_lt (pow_pos (lt_min_iff.mp hs).2 3)
    (pow_lt_pow_left₀ (nearer hx) (norm_nonneg _) (by decide))

end Tilt

end Shooting
end Tidal

end ThreeBody.Space
