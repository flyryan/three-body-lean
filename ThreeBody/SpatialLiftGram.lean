module

public import ThreeBody.SpatialLiftLaunch

/-! # The exact Gram inequalities for a direction and a velocity -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

lemma schwarz (x y : E) : ⟪x,y⟫^2 ≤ ‖x‖^2*‖y‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rwa [mul_pow,sq_abs] at h

lemma unit_gram (hx : ‖x‖=1) (hd : ‖d‖=1) (y : E) :
    ⟪x,d⟫^2 ≤ 1 ∧ ⟪x,y⟫^2 ≤ ‖y‖^2 ∧
    (⟪y,d⟫-⟪x,y⟫*⟪x,d⟫)^2 ≤ (1-⟪x,d⟫^2)*(‖y‖^2-⟪x,y⟫^2) := by
  refine ⟨by simpa [hx,hd] using schwarz x d,by simpa [hx] using schwarz x y,?_⟩
  have nh (w : E) : ‖w-⟪x,w⟫ • x‖^2=‖w‖^2-⟪x,w⟫^2 := by
    rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm x w,norm_smul,
      Real.norm_eq_abs,hx,mul_one,sq_abs]
    ring
  have hh := schwarz (y-⟪x,y⟫ • x) (d-⟪x,d⟫ • x)
  rw [nh,nh,inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,hd,
    real_inner_comm x y] at hh
  linarith only [hh]

lemma space_gram (hx : 0 < ‖x‖) (hd : ‖d‖=1) (y : E) :
    let z := ⟪x,d⟫/‖x‖
    let η := ⟪y,d⟫/‖x‖
    let ρ := ⟪x,y⟫/‖x‖^2
    let V₀ := ‖y‖^2/‖x‖^2
    z^2 ≤ 1 ∧ ρ^2 ≤ V₀ ∧ (η-ρ*z)^2 ≤ (1-z^2)*(V₀-ρ^2) := by
  have h : ‖‖x‖⁻¹ • x‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hx.ne']
  have h₁ : ⟪‖x‖⁻¹ • x,‖x‖⁻¹ • y⟫=⟪x,y⟫/‖x‖^2 := by
    rw [real_inner_smul_left,real_inner_smul_right]
    ring
  have h₂ (u : E) : ⟪‖x‖⁻¹ • u,d⟫=⟪u,d⟫/‖x‖ := by
    rw [real_inner_smul_left,div_eq_inv_mul]
  have h₃ : ‖‖x‖⁻¹ • y‖^2=‖y‖^2/‖x‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,mul_pow,inv_pow,div_eq_inv_mul]
  simpa only [h₁,h₂,h₃] using unit_gram h hd (‖x‖⁻¹ • y)

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
