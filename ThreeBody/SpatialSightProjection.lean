module

public import ThreeBody.SpatialPassageTests

/-! # A projected Kepler velocity and its extreme values -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Sight
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}

open ThreeBody.Space.Tidal.Passage (Comparison Side distance vector rate)
open Beyond (ratio)
variable {X Y : ℝ → E} {p q : E}
lemma normal_first (x y : E) : ⟪x,moment x y⟫ = 0 := by
  simp [dot3,moment]
  ring

lemma normal_second (x y : E) : ⟪y,moment x y⟫ = 0 := by
  simp [dot3,moment]
  ring

lemma cross_dot (p y j : E) :
    ⟪moment p j,moment y j⟫ = ⟪p,y⟫*‖j‖^2 - ⟪p,j⟫*⟪y,j⟫ := by
  simp [dot3,norm3,moment]
  ring

lemma hodograph (M : Masses) (x y : E) :
    moment y (moment x y) =
      gm M • RadialPhase.vector (gm M) x y + (gm M/‖x‖) • x := by
  rw [Passage.triple,real_inner_self_eq_norm_sq,real_inner_comm x y,RadialPhase.vector,
    smul_sub,smul_smul,smul_smul]
  have hk := (gm_pos M).ne'
  rw [mul_sub,mul_div_cancel₀ _ hk,mul_div_cancel₀ _ hk,mul_one_div]
  module

/-- A projected velocity on a Kepler ellipse consists of a constant and
a dot product with the instantaneous radius direction. -/
lemma velocity (M : Masses) (p x y : E) :
    ⟪p,y⟫*‖moment x y‖^2 =
      gm M * ⟪moment p (moment x y),RadialPhase.vector (gm M) x y⟫ +
        (gm M/‖x‖) * ⟪moment p (moment x y),x⟫ := by
  have h := cross_dot p y (moment x y)
  rw [normal_second,mul_zero,sub_zero,hodograph M,inner_add_right,
    real_inner_smul_right,real_inner_smul_right] at h
  exact h.symm

lemma extreme (h : ⟪p,x⟫ = 0) : ⟪moment p (moment x y),x⟫^2 =
    ‖moment p (moment x y)‖^2 * ‖x‖^2 := by
  rw [Passage.determinant,moment_norm p (moment x y),real_inner_comm x (moment x y),normal_first,h]
  ring

end Tidal.Sight

end ThreeBody.Space
