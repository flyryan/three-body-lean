module

public import ThreeBody.SpaceFlyoutMomentsConsecutive

/-! # The regularized impulse is almost radial, including at a contact -/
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
namespace Tidal.Shooting.Precise
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)

open Tidal.Shooting.Moments
open Tidal.RadialPhase (reaction vector)
variable (g : Trial p k D f)
include g

lemma inward (ht : 0 ≤ t) :
    ⟪impulse f t, lenz mass f t⟫ = -pairing f t := by
  have hp : 0 ≤ ‖pair (f t)‖ := norm_nonneg _
  rcases hp.eq_or_lt with hz|hx
  · have h := norm_eq_zero.mp hz.symm
    simp [impulse,show lengthAt f t = 0 from hz.symm,pairing,h]
  have ho := Ejection.outside_regular (g.tail.apart ht) hx
  rw [RadialPhase.lenz_regular mass ho,impulse,pairing,vector,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (pair (deriv f t)) (pair (f t)),show lengthAt f t = ‖pair (f t)‖ from rfl,central]
  field_simp
  ring

lemma radial_error (ht : 0 ≤ t) :
    ‖impulse f t + pairing f t • lenz mass f t‖ ≤ |signed f t| := by
  have he := g.leg.vector_energy (t:=t) ht
  have h₁ : ‖lenz mass f t‖^2 ≤ 1 := by
    rw [he]
    apply add_le_of_nonpos_right
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg
      (by linarith only [(g.energy ht).2]) (sq_nonneg _)
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [norm_add_sq_real,norm_smul,real_inner_smul_right,inward g ht,mul_pow,
    Real.norm_eq_abs,sq_abs,sq_abs,g.impulse_sq ht]
  linarith only [g.areas ht,mul_le_mul_of_nonneg_left h₁ (sq_nonneg (pairing f t))]

lemma impulse_close (hk : |k| ≤ 1/100000) (ht : 0 ≤ t) :
    ‖impulse f t - pairing f t • base‖ ≤ 3/100000 := by
  rw [show impulse f t - pairing f t • base = impulse f t + pairing f t • lenz mass f t -
     pairing f t • (lenz mass f t + base) by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  linarith only [(radial_error g ht).trans (little_spin g hk ht),
    mul_le_mul (g.radial ht) (vector_close g hk ht) (norm_nonneg _) (by norm_num)]

lemma radial_product (ht : 0 ≤ t) :
    |pairing f t| * ‖impulse f t‖ ≤ 4 * lengthAt f t := by
  have hw : |pairing f t| ≤ ‖impulse f t‖ := by
    rw [impulse,norm_smul_of_nonneg (show 0 ≤ lengthAt f t from norm_nonneg _)]
    exact abs_real_inner_le_norm _ _
  linarith only [mul_le_mul_of_nonneg_right hw (norm_nonneg (impulse f t)),g.oval ht,
    sq_nonneg (lengthAt f t)]

lemma close_weighted (hk : |k| ≤ 1/100000) (ht : 0 ≤ t) :
    |pairing f t| * ‖pair (f t) - lengthAt f t • base‖ ≤ (45/10^6)*lengthAt f t := by
  have he := g.leg.vector_dist (t:=t) ht
  have hr : 0 ≤ lengthAt f t := norm_nonneg _
  have hs : ‖impulse f t‖ = lengthAt f t * ‖pair (deriv f t)‖ := norm_smul_of_nonneg hr _
  rw [g.norm_spin ht,central,←hs] at he
  rw [show pair (f t) - lengthAt f t • base =
    pair (f t) + lengthAt f t • lenz mass f t -
      lengthAt f t • (lenz mass f t + base) by module]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)).trans
  rw [he,norm_smul_of_nonneg hr]
  have h₁ := mul_le_mul (radial_product g ht) (little_spin g hk ht)
    (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul (g.radial ht) (vector_close g hk ht) (norm_nonneg _) (by norm_num)
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hr,hr]

end Tidal.Shooting.Precise

end ThreeBody.Space
