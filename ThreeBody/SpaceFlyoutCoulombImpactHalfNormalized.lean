module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfClock
public import ThreeBody.SpaceFlyoutCoulombImpactOctNormalized

/-! # The binary clock through the first derivative of the tidal field -/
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
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j


theorem weighted_normalized (hf : Half τ ρ ψ α 0 (2*γ) (5*χ) (11*v/7)) (ha : α=10*κ*h) :
    Half τ ρ (fun t => ((t-τ)^2 / ρ t^3 / (2/(9*κ))-1)/ρ t)
      (-3*h) (72/7*h^2) (-800/21*h^3-γ/(6*κ))
      (80000/539*h^4+14/11*h*(γ/κ)-3/11*(χ/κ)) (-v/(14*κ)) := by
  have hp := j.mu
  have hc := j.weighted_clock hf (c₀ := 4*h) (c₁ := -120/7*h^2) (c₂:=1600/21*h^3+γ/(3*κ))
    (c₃ := -80000/231*h^4-98/33*h*(γ/κ)+7/11*(χ/κ))
    (by rw [ha]; ring) (by rw [ha]; ring) (by rw [ha];field_simp;ring) (by rw [ha];field_simp;ring)
  have hu : Half τ ρ (fun t => (1/(2*κ))*massTerm κ ρ ν t)
      (5*h) 0 (γ/(2*κ)) (χ/κ) (2*v/(7*κ)) := by
    apply ((j.speed_half hf).scale (1/(2*κ))).simplify
    · rw [ha];field_simp;ring
    · ring
    · ring
    · ring
    ring
  have hr := Half.gap j.scales
  have hz := (Half.fixed j.scales 1).sub (hr.mul hc)
  have hg := ((hu.mul hz).mul hz).add (hc.mul ((hr.mul hc).sub (Half.fixed j.scales 2)))
  apply (hg.simplify (α := -3*h) (β := 72/7*h^2) (γ := -800/21*h^3-γ/(6*κ))
    (δ := 80000/539*h^4+14/11*h*(γ/κ)-3/11*(χ/κ))
    (ξ := -v/(14*κ)) (by ring) (by ring) (by ring) (by ring) (by ring)).eq
  filter_upwards [j.gap,j.quotient] with t ht he
  rw [he]
  field_simp
  ring


end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
