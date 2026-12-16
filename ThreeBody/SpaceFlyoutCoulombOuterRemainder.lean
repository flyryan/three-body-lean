module

public import ThreeBody.SpaceFlyoutCoulombOuterRoom

/-! # Cancelling the dipole to make exterior energy errors integrable -/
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

namespace BinaryEnd
open Detection (rho innerRadius outerRadius positive_gravity)
open Scattering (Tracks Decay limited fixed integrate)
open RadialPhase (instant pairing lenz central)
variable {P₁ Z₁ : Triple3} {k l δ ε η h₀ ω θ₀ : ℝ} {p q p₀ q₀ α β : ℝ → ℝ}
  {R S J₁ F G F₁ G₁ : ℝ → E}
open Flyout (left right left_pos right_pos)
open Scattering (remValue remForce)
open RadialPhase (edge_small surplus residual potential_split)
open Newton.Transport (near_remainder)

namespace Room
variable (j : Room M f b t)
include j

lemma space (ha : |a| ≤ 1) :
    gap M f t + ‖a • pair (f t)‖ ≤ ‖Scattering.center M (f t)‖ := by
  rw [Scattering.center,norm_neg]
  have hh := (edge_small ha (f t)).trans j.away
  change gap M f t + _ ≤ rho M f t
  unfold gap at hh ⊢
  linarith only [hh]

lemma gradient (ha : |a| ≤ 1) :
    ‖remForce M (f t) a‖ ≤ 3*b^2/gap M f t^4 := by
  have hd := j.pos
  exact (near_remainder hd (j.space ha)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((edge_small ha _).trans j.limited) 2) (by norm_num)) (by positivity))

lemma value (ha : |a| ≤ 1) :
    ‖remValue M (f t) a‖ ≤ b^2/gap M f t^3 := by
  have hd := j.pos
  have he := j.space ha
  have hb : gap M f t ≤ ‖Scattering.center M (f t) + a • pair (f t)‖ := by
    have hz := norm_sub_le (Scattering.center M (f t) + a • pair (f t)) (a • pair (f t))
    rw [add_sub_cancel_right] at hz
    exact le_of_add_le_add_right (he.trans hz)
  exact (Scattering.defect_bound hd ((le_add_of_nonneg_right (norm_nonneg _)).trans he)
    hb).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((edge_small ha _).trans j.limited) 2) (by positivity))

lemma inverse_cube : 1/gap M f t^3 ≤ 8*b/t^2 := by
  have ht := j.time
  have hd := j.pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact j.square

lemma value_decay (ha : |a| ≤ 1) : ‖remValue M (f t) a‖ ≤ 8*b^3/t^2 := by
  have hh := mul_le_mul_of_nonneg_left j.inverse_cube (sq_nonneg b)
  apply (j.value ha).trans
  convert! hh using 1 <;> ring

lemma velocity_decay (ha : |a| ≤ 1) :
    ‖⟪deriv (jacobi M f) t,remForce M (f t) a⟫‖ ≤ 48*b^4/t^3 := by
  have ht := j.time
  have hd := j.pos
  have hb : 0 ≤ b := (show 0 ≤ lengthAt f t from norm_nonneg _).trans j.limited
  have hv : ‖deriv (jacobi M f) t‖ ≤ 2*b*gap M f t/t :=
    (le_div_iff₀' ht).mpr j.product
  rw [Real.norm_eq_abs]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul hv (j.gradient ha) (norm_nonneg _) (by positivity)).trans
  calc
    _ = (6*b^3/t)*(1/gap M f t^3) := by field_simp;ring
    _ ≤ (6*b^3/t)*(8*b/t^2) := mul_le_mul_of_nonneg_left j.inverse_cube (by positivity)
    _ = _ := by ring

end Room

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
