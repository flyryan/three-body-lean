module

public import ThreeBody.SpaceFlyoutCoulombAngularBound

/-! # The radial force to leading order, including during pair collisions -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

open Ejection (Short radialSpeed radialAccel distance)
open Ejection.Cycle (masses)
open Detection (rho innerRadius outerRadius gravity positive_gravity)
open Forward (split_size)
open BoundedPair (binding binding_pos)
namespace Drifting

variable {d₀ ℓ₀ : ℝ}
open Shooting.Inclined (total angular_vector vector_eq)

namespace Remote
variable (j : Remote M e D f)

lemma pull_offset (hy : 0 < ‖y‖) (h : ‖x - -y‖ ≤ ℓ) (hh : 2*ℓ ≤ ‖y‖) :
    ‖pull x - pull (-y)‖ ≤ 16*ℓ/‖y‖^3 := by
  have hh₁ := norm_sub_norm_le (-y) x
  rw [norm_neg,norm_sub_rev] at hh₁
  have hh₂ : ‖y‖/2 ≤ ‖x‖ := by linarith
  have hh₃ : ‖y‖/2 ≤ ‖-y‖ := by rw [norm_neg];linarith
  refine (Newton.pull_lip (_root_.half_pos hy) hh₂ hh₃).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h two_pos.le)
    (pow_nonneg (_root_.half_pos hy).le 3)).trans ?_
  apply le_of_eq
  ring

lemma exterior_error (M : Masses) (hp : 0 < ‖Flyout.offset M P‖)
    (hx : ‖pair P‖ ≤ ℓ) (hr : 2*ℓ ≤ ‖Flyout.offset M P‖) :
    ‖Flyout.offset M (M.accel P) - Detection.gravity M • pull (-Flyout.offset M P)‖ ≤
      Detection.gravity M * (16*ℓ/‖Flyout.offset M P‖^3) := by
  have hl := Flyout.left_pos M
  have hs := Flyout.right_pos M
  have h₀ := Flyout.split M
  have h₁ : ‖P.2.1-P.1 - -Flyout.offset M P‖ ≤ ℓ := by
    rw [←neg_sub P.1,Flyout.first,neg_sub_neg,sub_add_cancel_left,norm_neg,
      norm_smul,Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hx
  have h₂ : ‖P.2.2-P.1 - -Flyout.offset M P‖ ≤ ℓ := by
    rw [←neg_sub P.1,Flyout.second,neg_sub_neg,sub_add_cancel_left,norm_neg,
      norm_smul,norm_neg,Real.norm_of_nonneg hl.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hx
  have hz (a b c : E) : Flyout.left M • a + Flyout.right M • b - c =
      Flyout.left M • (a-c)+Flyout.right M • (b-c) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,h₀,one_smul]
  have hm := positive_gravity M
  unfold Detection.gravity at *
  rw [Flyout.offset_accel,←smul_sub,hz,norm_smul,Real.norm_of_nonneg hm.le]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hl.le,Real.norm_of_nonneg hs.le]
  simpa only [←add_mul,h₀,one_mul] using add_le_add
    (mul_le_mul_of_nonneg_left (pull_offset hp h₁ hr) hl.le)
    (mul_le_mul_of_nonneg_left (pull_offset hp h₂ hr) hs.le)

end Remote

end Drifting

end Tidal.LongRange

end ThreeBody.Space
