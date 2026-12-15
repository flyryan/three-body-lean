module

public import ThreeBody.SpaceFlyoutMomentsWork

/-! # Uniform bounds for both virial primitives on closed legs -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
variable {j W : ℝ}

structure Limits (r j d h a W : ℝ) : Prop where
  positive : 0 ≤ r
  extent : r ≤ 11/10
  spin : |j| ≤ 3/200000
  pair : |d| ≤ 11/10
  drift : |h+2| ≤ 1/200000
  effect : |a| ≤ 1/40000000
  torque : |W| ≤ 1/40000000

namespace Limits
variable (H : Limits r j d h a W)
include H

lemma weight_bound : |Kick.weight r j| ≤ 27/10 := by
  have h₁ := H.positive
  rw [Kick.weight,abs_of_nonneg (by positivity)]
  have hh := abs_le.mp H.spin
  linarith only [sq_le_sq' hh.1 hh.2,H.extent,pow_le_pow_left₀ h₁ H.extent 2]

lemma first_bound : |Kick.first r j d| ≤ 3 := by
  rw [Kick.first,abs_mul]
  exact (mul_le_mul H.weight_bound H.pair (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma second_bound : |Kick.second r| ≤ 1 := by
  have hh := H.positive
  rw [Kick.second,abs_of_nonneg (by positivity)]
  linarith only [pow_le_pow_left₀ hh H.extent 4,pow_le_pow_left₀ hh H.extent 3]

lemma j_square : j^2 ≤ (3/200000:ℝ)^2 :=
  sq_le_sq' (abs_le.mp H.spin).1 (abs_le.mp H.spin).2

lemma second_diff : |Kick.two r j d - Kick.first r j d| ≤ 1/5000000000 := by
  rw [Kick.two,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 5/8*j^2)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left H.j_square (by norm_num : (0:ℝ) ≤ 5/8))
    H.pair (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma error : |defect r j d h a W| ≤ 7/100000 := by
  have hr := H.positive
  have ha : |6*r^2+5*r| ≤ 13 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [H.extent,pow_le_pow_left₀ hr H.extent 2]
  have hb : |5/4*h-2| ≤ 5 := by
    have hw := abs_le.mp H.drift
    rw [abs_le]
    constructor <;> linarith only [hw.1,hw.2]
  have h₁ := mul_le_mul H.drift ha (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hb H.j_square (sq_nonneg _) (by norm_num)
  have h₃ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left H.spin
      (by norm_num : (0:ℝ) ≤ 5/4)) H.torque (abs_nonneg _) (by norm_num))
    H.pair (abs_nonneg _) (by norm_num)
  have h₄ := mul_le_mul H.weight_bound H.effect (abs_nonneg _) (by norm_num)
  unfold defect
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) (le_refl _))
  apply le_trans (add_le_add (add_le_add (abs_add_le _ _) (le_refl _)) (le_refl _))
  simp only [abs_mul,abs_of_nonneg (sq_nonneg j),abs_of_pos (by norm_num : (0:ℝ) < 5/4)]
  linarith only [h₁,h₂,h₃,h₄]

end Limits

end Tidal.Shooting.Moments

end ThreeBody.Space
