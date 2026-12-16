module

public import ThreeBody.SpaceFlyoutCoulombImpactAlign

/-! # Outer Gram data directly from a collision imprint and the conserved spin -/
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
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
variable {θ₀ σ₀ σ₁ θ₁ γ₁ h₁ : ℝ}

open Ejection.Frame (send)
variable {O : E ≃ₗᵢ[ℝ] E} {z' : ℝ → Phase}

structure OuterGram (x y A B : E) : Prop where
  nx : ‖x‖=‖A‖
  ny : ‖y‖=‖B‖
  xy : ⟪x,y⟫=⟪A,B⟫

lemma Site.speed_id (j : Site M e D f s) (H : MaximalFlight M Q V D f) :
    inertiaAt M f s * (outerMass M * ‖deriv (jacobi M f) s‖ ^2) =
      dilationAt M f s ^2 + spinSquare M Q V := by
  have h := j.radial_kinetic H.flight.origin (regular_start H)
  rwa [H.position,H.velocity.deriv] at h

theorem Site.outer_gram (j : Site M e D f s) (k : Site M e' D' f' t)
    (H : MaximalFlight M Q V D f) (H' : MaximalFlight M Q' V' D' f')
    (h : Matches (inertiaAt M f) s (inertiaAt M f') t)
    (hs : spinSquare M Q' V'=spinSquare M Q V) :
    OuterGram (jacobi M f s) (deriv (jacobi M f) s)
      (jacobi M f' t) (deriv (jacobi M f') t) := by
  have hD : dilationAt M f s=dilationAt M f' t := by rw [dilationAt,dilationAt,h.rate]
  have hi := h.size
  have hx := j.speed_id H
  rw [hi,hD,←hs,←k.speed_id H'] at hx
  have hi' : 0 < inertiaAt M f' t := by
    rw [k.inertia]
    exact mul_pos (outer_pos M) (pow_pos k.radius_pos 2)
  have hp := (outer_pos M).ne'
  rw [j.inertia,k.inertia] at hi
  rw [j.expansion,k.expansion] at hD
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mul_left_cancel₀ hp hi),
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (mul_left_cancel₀ hp (mul_left_cancel₀ hi'.ne' hx)),mul_left_cancel₀ hp hD⟩

end Impact

end Tidal.LongRange

end ThreeBody.Space
