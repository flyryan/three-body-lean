module

public import ThreeBody.SpatialKickChange

/-! # A change of pair velocity transverse to the line -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Retune
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Trial Outcome)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
variable {M : Masses} {Q V P Z : Triple3} {x y u v w z a b d c : E}
  {p q t s r ε α β : ℝ} {D : Set ℝ} {f : ℝ → Triple3}

/-- Change in the total angular momentum expressed in relative coordinates. -/
def torque (M : Masses) (x y a b : E) :=
  innerMass M • moment x a + outerMass M • moment y b

lemma reverse (x y : E) : moment y x = - moment x y := by
  ext i
  fin_cases i <;> simp [moment] <;> ring

lemma sideways (hx : x ≠ 0) : ∃ a : E, moment x a ≠ 0 := by
  by_contra! h
  have h₁ := congrArg (fun v : E => v 2) (h Shooting.Tilt.normal)
  have h₂ := congrArg (fun v : E => v 2) (h Shooting.Tilt.base)
  have h₃ := congrArg (fun v : E => v 1) (h Shooting.Tilt.base)
  simp [moment,Shooting.Tilt.base,Shooting.Tilt.normal] at h₁ h₂ h₃
  apply hx
  ext i
  fin_cases i <;> simp [h₁,h₂,h₃]

lemma along (hx : x ≠ 0) (hy : y ≠ 0) (h : moment x y = 0) :
    ∃ r : ℝ, r ≠ 0 ∧ y = r • x := by
  have hz := norm_ne_zero_iff.mpr hx
  let d := ‖x‖⁻¹ • x
  have hd : ‖d‖ = 1 := by
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hz]
  have ha : moment d y = 0 := by unfold d; rw [moment_scale,h,smul_zero]
  have he := LongRange.collinear hd ha
  unfold d at he
  rw [smul_smul] at he
  refine ⟨_,?_,he⟩
  intro hr
  exact hy (by rw [he,hr,zero_smul])

end Tidal.Retune

end ThreeBody.Space
