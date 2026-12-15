module

public import ThreeBody.SpatialAverageSemimajor

/-! # Angle bounds and the scaling of the closest approach coefficient -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Average
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Shooting.Tilt (Chosen initial mass)
variable {p v : ℝ}
open Shooting.Tilt (axis base axis_norm base_norm)
variable (g : Chosen v k D f) (m : Match v f (mass.energyOf initial (Shooting.Tilt.velocity v k)) l θ W d)

lemma orientation (hu : ‖d‖ = 1) (hy : ‖y-axis‖ ≤ 1/140) (hd : ‖d-base‖ ≤ 1/1000) :
    591/1000 ≤ ⟪y,d⟫ ∧ ⟪y,d⟫ ≤ 609/1000 := by
  have ha := abs_real_inner_le_norm (y-axis) d
  have hb := abs_real_inner_le_norm axis (d-base)
  rw [inner_sub_left,hu,mul_one,abs_le] at ha
  rw [inner_sub_right,axis_norm,one_mul,
    show ⟪axis,base⟫ = 3/5 by norm_num [dot3,axis,base],abs_le] at hb
  constructor <;> linarith only [ha,hb,hy,hd]

lemma perpendicular (hu : ‖d‖ = 1) (hy : 139/140 ≤ ‖y‖ ∧ ‖y‖ ≤ 141/140)
    (hb : 591/1000 ≤ ⟪y,d⟫ ∧ ⟪y,d⟫ ≤ 609/1000) :
    783/1000 ≤ ‖moment d y‖ ∧ ‖moment d y‖ ≤ 817/1000 := by
  have he := moment_norm d y
  rw [hu,real_inner_comm] at he
  have hp : 0 ≤ ⟪y,d⟫ := (by norm_num : (0:ℝ) ≤ 591/1000).trans hb.1
  have h₁ := pow_le_pow_left₀ (by norm_num) hy.1 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) hy.2 2
  have h₃ := pow_le_pow_left₀ (by norm_num) hb.1 2
  have h₄ := pow_le_pow_left₀ hp hb.2 2
  constructor <;> nlinarith only [he,h₁,h₂,h₃,h₄,norm_nonneg (moment d y)]

lemma depth_scale (M : Masses) (hv : 0 < v) (a : ℝ) (W d : E) :
    depth M a (v⁻¹ • W) d = v^6 * depth M a W d := by
  have hc : coefficient M a (v⁻¹ • W) d = v^3 • coefficient M a W d := by
    rw [coefficient,coefficient,norm_smul_of_nonneg (inv_pos.mpr hv).le,
      real_inner_smul_left,area_right,smul_smul,smul_smul,mul_pow,inv_pow]
    congr 1
    field_simp
  rw [depth,depth,hc,norm_smul_of_nonneg (pow_pos hv 3).le,mul_pow,←pow_mul,mul_div_assoc]

end Tidal.Average

end ThreeBody.Space
