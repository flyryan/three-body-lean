module

public import ThreeBody.SpaceFlyoutCoulombOrbitDerivative

/-! # Convergent vector and eccentricity frames, including degenerate ellipses -/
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
open Scattering (side turn_inverse side_inverse turn_cancel side_cancel)
local notation "roll" => Scattering.turn

lemma disk (h : Scattering.Frame A B k l) : k^2+l^2 ≤ 1 := by
  have h₁ : ‖A‖^2 = 1-k^2 := eq_sub_of_add_eq h.first
  have h₂ : ‖B‖^2 = 1-l^2 := eq_sub_of_add_eq h.second
  have h₃ : ⟪A,B⟫ = -(k*l) := eq_neg_of_add_eq_zero_left h.perp
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm A B) 2
  rw [sq_abs,h₃,neg_sq,mul_pow,mul_pow,h₁,h₂] at hh
  linarith only [hh]

structure Aligned (M : Masses) (e : ℝ) (D : Set ℝ) (f : ℝ → Triple3)
    (W A B : E) (k l : ℝ) : Prop extends Ray M e D f W where
  vectors : Bases (first M e f) (second M e f) (angle M e f W) A B
  scalars : Bases (rise M e f) (fall M e f) (angle M e f W) k l

lemma Aligned.frame (j : Aligned M e D f W A B k l) : Scattering.Frame A B k l :=
  Scattering.Frame.closed
    (j.safe.mono fun t ht => ht.frame.turning (-angle M e f W t))
    (j.vectors.a.limit (by decide)) (j.vectors.b.limit (by decide))
    (j.scalars.a.limit (by decide)) (j.scalars.b.limit (by decide))

theorem Ray.aligned (j : Ray M e D f W) :
    ∃ A B k l, Aligned M e D f W A B k l := by
  have ha := j.regular.mono fun _ ht => ht.angle_rate W
  obtain ⟨A,B,hv⟩ := converge j.regular_pieces j.first_bound j.second_bound
    (j.regular.mono fun t ht => ⟨ht.continuous.1,ht.continuous.2.1,ht.angle_cont W⟩)
    j.phase_error j.field_change j.dV (fast:=rapid M f) ha
    (j.regular.mono fun _ ht => ht.vectors)
  obtain ⟨k,l,hs⟩ := converge j.regular_pieces j.rise_bound j.fall_bound
    (j.regular.mono fun t ht => ⟨ht.continuous.2.2.1,ht.continuous.2.2.2,ht.angle_cont W⟩)
    j.phase_error j.dS j.dC (fast:=rapid M f) ha
    (j.regular.mono fun _ ht => ht.scalars)
  exact ⟨A,B,k,l,j,hv,hs⟩

lemma Safe.recover (j : Safe M e f t) :
    rel f t = (gm M/localScale M e f t^2) •
      ((1-fall M e f t) • first M e f t + rise M e f t • second M e f t) := by
  by_cases ho : Sundman.ordinary (f t)
  · rw [j.first_eq ho,j.second_eq ho,j.rise_eq ho,j.fall_eq ho,localScale_eq j.law ho]
    exact (j.state ho).recover.1.symm
  have hz := j.contact ho
  have hx : rel f t = 0 := norm_eq_zero.mp hz
  simp [hx,fall,rise,RadialPhase.pairing_zero hz,hz]

end BinaryEnd

end Tidal.LongRange

end ThreeBody.Space
