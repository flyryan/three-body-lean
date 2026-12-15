module

public import ThreeBody.SpatialShearInvariants

/-! # Bounds uniform in the outward launch speed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shear
open Burrau
open Flyout (innerMass outerMass inner_pos outer_pos)
open Shooting.Inclined (total angular_vector)
open BoundedPair (Tail Trial Outcome turn lengthAt clearance)
open Ejection (jacobi separation radialSpeed)
open Detection (innerRadius rho)
open RadialPhase (Leg lenz reaction response)
open LongRange (Contacts RepeatTest moment_scale moment_add moment_self)
open Average (area_right)
open Beyond (combined ratio outer)
variable {M : Masses} {Q V P Z : Triple3} {X Y : ℝ → E}
  {x y z u w K N : E} {D : Set ℝ} {f : ℝ → Triple3}
  {p q t s r T e v L a b c d j k S A B R σ : ℝ}

namespace Example
open Shooting.Tilt (mass base normal base_norm normal_norm weight gravity)
open Retune (Same shift shift_pair shift_outer)


def speed (p s : ℝ) := p-s*transverse p s/1368

structure Window (p s : ℝ) : Prop where
  fast : 1 ≤ p
  tiny : |p*s| ≤ 1

namespace Window
variable (h : Window p s)
include h

lemma radius : |s| ≤ 1 := by
  have hp := zero_lt_one.trans_le h.fast
  have hu := h.tiny
  rw [abs_mul,abs_of_pos hp] at hu
  exact (le_mul_of_one_le_left (abs_nonneg s) h.fast).trans hu

lemma bound : |transverse p s| ≤ 1/500 := by
  rw [transverse,mul_assoc,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2736/1403569),
    abs_of_pos (by positivity : 0 < 1+s^2)]
  apply (div_le_iff₀ (by positivity : 0 < 1+s^2)).mpr
  linarith only [sq_nonneg s,h.tiny]

lemma norm_le : ‖correction p s‖ ≤ 2 := by
  have hr : ‖ray s‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num : (0:ℝ) ≤ 2)
    rw [ray_length]
    have hu := pow_le_pow_left₀ (abs_nonneg _) h.radius 2
    rw [sq_abs] at hu
    linarith only [hu]
  rw [correction,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul h.bound hr (norm_nonneg _) (by norm_num)).trans (by norm_num)

lemma positive : 0 < speed p s := by
  have hb := mul_le_mul h.radius h.bound (abs_nonneg _) zero_le_one
  rw [←abs_mul] at hb
  unfold speed
  linarith only [h.fast,(le_abs_self _).trans hb]

lemma square : p^2 ≤ speed p s^2+1/100 := by
  have hb := mul_le_mul h.tiny h.bound (abs_nonneg _) zero_le_one
  rw [←abs_mul] at hb
  unfold speed
  linarith only [(le_abs_self _).trans hb,sq_nonneg (s*transverse p s)]

lemma minimum : 99/100 ≤ speed p s^2 := by
  have hu := h.fast
  nlinarith only [hu,h.square]

end Window

end Example

end Tidal.Shear

end ThreeBody.Space
