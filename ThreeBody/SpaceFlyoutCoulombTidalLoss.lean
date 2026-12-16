module

public import ThreeBody.SpaceFlyoutCoulombFrameConvergence

/-! # The small tidal force absorbs the singular pair speed -/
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
open Scattering (axisU axisV eccS eccC BoundState driftK driftC driftS driftQ driftD)
def strength (M : Masses) (f : ℝ → Triple3) (t : ℝ) :=
  2*(M.G*M.m₁)/gap M f t^3

lemma Room.tide_le (hr : Room M f b t) :
    ‖tide M f t‖ ≤ strength M f t * lengthAt f t := by
  rw [strength,div_mul_eq_mul_div]
  exact RadialPhase.field_estimate M hr.pos hr.clear

lemma Room.strength_le (hr : Room M f b t) :
    ‖strength M f t‖ ≤ 2*(M.G*M.m₁)*(8*b)/t^2 := by
  have hp := mul_pos two_pos (mul_pos M.grav M.h₁)
  rw [strength,Real.norm_of_nonneg (div_nonneg hp.le (pow_pos hr.pos _).le)]
  convert! mul_le_mul_of_nonneg_left hr.inverse_cube hp.le using 1 <;> ring

namespace Ray
variable (j : Ray M e D f W)
include j

lemma strength_bound : Decay 2 (strength M f) := by
  obtain ⟨b,hb,hh⟩ := j.room
  exact ⟨2*(M.G*M.m₁)*(8*b), (mul_pos (mul_pos two_pos (mul_pos M.grav M.h₁))
    (by positivity)).le, hh.mono fun _ ht => ht.strength_le⟩

lemma tide_bound : Decay 2 (tide M f) := by
  obtain ⟨_,_,hh⟩ := j.room
  refine (j.strength_bound.mul j.distance).dom ?_
  filter_upwards [hh] with t ht
  exact ht.tide_le.trans (le_abs_self _)

lemma reaction_bound : Decay 2 (fun t => ‖velPair f t‖ * ‖tide M f t‖) := by
  obtain ⟨_,_,hh⟩ := j.room
  refine (j.strength_bound.mul j.relative_speed).dom ?_
  filter_upwards [hh] with t ht
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_comm ‖velPair f t‖ ‖tide M f t‖,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht.tide_le (norm_nonneg _)).trans (le_abs_self _)

lemma kinetic_work : Decay 2 (fun t => ⟪velPair f t,tide M f t⟫) := by
  apply j.reaction_bound.dom
  filter_upwards with t
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact abs_real_inner_le_norm _ _

lemma relative_force : Decay 2 (fun t => ⟪rel f t,tide M f t⟫) :=
  j.size.inner j.tide_bound

lemma field_change : Decay 2 (fun t => driftC (gm M) (rel f t) (velPair f t) (tide M f t)) := by
  apply (((j.relative_speed.mul j.tide_bound.norm).const_mul 2).div_const (gm M)).dom
  filter_upwards with t
  rw [driftC]
  apply (norm_sub_le _ _).trans
  have hk := gm_pos M
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hk,norm_neg]
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self _) hk.le)
  change _ ≤ 2*(‖rel f t‖*‖velPair f t‖*‖tide M f t‖)/gm M
  have h₁ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (rel f t) (tide M f t))
    (norm_nonneg (velPair f t))
  have h₂ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (rel f t) (velPair f t))
    (norm_nonneg (tide M f t))
  field_simp
  linarith only [h₁,h₂]

end Ray

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
