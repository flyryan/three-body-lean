module

public import ThreeBody.SpaceFlyoutCoulombImpactOctClock

/-! # Cancellation of the clock terms through fourth degree -/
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


lemma divided_clock (hf : Tendsto (fun t => (ψ t-α-2*γ*ρ t^2)/ρ t^3) (𝓝[≠] τ) (𝓝 (5*χ)))
    (ha : α=10*κ*h) :
    Jet3 τ ρ (clockTerm κ τ ρ ν) (4*h) (-120/7*h^2) (1600/21*h^3+γ/(3*κ))
      (-80000/231*h^4-98/33*h*(γ/κ)+7/11*(χ/κ)) := by
  have hp := j.mu
  have hv := j.jet_clock hf (c₀ := 4*h) (c₁ := -120/7*h^2) (c₂:=1600/21*h^3+γ/(3*κ))
    (by rw [ha]; ring) (by rw [ha]; ring) (by rw [ha];field_simp;ring)
  apply hv.simplify rfl rfl rfl
  rw [ha]
  field_simp
  ring

theorem divided_normalized (hf : Tendsto (fun t => (ψ t-α-2*γ*ρ t^2)/ρ t^3)
    (𝓝[≠] τ) (𝓝 (5*χ))) (ha : α=10*κ*h) :
    Jet3 τ ρ (fun t => ((t-τ)^2 / ρ t^3 / (2/(9*κ))-1)/ρ t)
      (-3*h) (72/7*h^2) (-800/21*h^3-γ/(6*κ))
      (80000/539*h^4+14/11*h*(γ/κ)-3/11*(χ/κ)) := by
  have hp := j.mu
  have hc := j.divided_clock hf ha
  have hu : Jet3 τ ρ (fun t => (1/(2*κ))*massTerm κ ρ ν t)
      (5*h) 0 (γ/(2*κ)) (χ/κ) := by
    apply ((j.jet_speed hf).scale (1/(2*κ))).simplify
    · rw [ha];field_simp;ring
    · ring
    · ring
    ring
  have hr := Jet3.variable_gap j.scales
  have hz := (Jet3.fixed j.scales 1).sub (hr.mul hc)
  have hg := ((hu.mul hz).mul hz).add (hc.mul ((hr.mul hc).sub (Jet3.fixed j.scales 2)))
  apply (hg.simplify (α := -3*h) (β := 72/7*h^2) (γ := -800/21*h^3-γ/(6*κ))
    (δ := 80000/539*h^4+14/11*h*(γ/κ)-3/11*(χ/κ))
    (by ring) (by ring) (by ring) (by ring)).eq
  filter_upwards [j.gap,j.quotient] with t ht he
  rw [he]
  field_simp
  ring

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
