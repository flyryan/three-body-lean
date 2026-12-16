module

public import ThreeBody.SpaceFlyoutCoulombImpactHigher

/-! # Separating the cubic dependence on energy from the tidal clock term -/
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
namespace Arc
variable (j : Arc κ α τ ρ ν ψ)
include j

lemma higher_speed (hf : Tendsto (fun t => (ψ t-α)/ρ t^2) (𝓝[≠] τ) (𝓝 (2*γ))) :
    Higher τ ρ (massTerm κ ρ ν) α 0 0 γ :=
  ⟨j.scales,by simpa only [zero_mul,sub_zero] using j.mass_tide hf⟩

lemma higher_clock (hf : Tendsto (fun t => (ψ t-α)/ρ t^2) (𝓝[≠] τ) (𝓝 (2*γ)))
    (ha : α=10*κ*h) :
    Higher τ ρ (clockTerm κ τ ρ ν) (4*h) (-120/7*h^2) 0 (1600/21*h^3+γ/(3*κ)) := by
  refine ⟨j.scales,?_⟩
  simp only [zero_mul,sub_zero]
  have hp := j.mu
  have hv := j.clock_tide hf (c₀ := 4*h) (c₁ := -120/7*h^2)
    (by rw [ha]; ring) (by rw [ha]; ring)
  convert! hv using 2
  rw [ha]
  field_simp
  ring

theorem higher_normalized (hf : Tendsto (fun t => (ψ t-α)/ρ t^2) (𝓝[≠] τ) (𝓝 (2*γ)))
    (ha : α=10*κ*h) :
    Higher τ ρ (fun t => ((t-τ)^2 / ρ t^3 / (2/(9*κ))-1)/ρ t)
      (-3*h) (72/7*h^2) 0 (-800/21*h^3-γ/(6*κ)) := by
  have hp := j.mu
  have hc := j.higher_clock hf ha
  have hu : Higher τ ρ (fun t => (1/(2*κ))*massTerm κ ρ ν t) (5*h) 0 0 (γ/(2*κ)) := by
    apply ((j.higher_speed hf).scale (1/(2*κ))).simplify
    · rw [ha]; field_simp; ring
    · ring
    · ring
    ring
  have hr := Higher.variable_gap j.scales
  have hz := (Higher.fixed j.scales 1).sub (hr.mul hc)
  have hg := ((hu.mul hz).mul hz).add (hc.mul ((hr.mul hc).sub (Higher.fixed j.scales 2)))
  apply (hg.simplify (α := -3*h) (β := 72/7*h^2) (γ := 0) (δ := -800/21*h^3-γ/(6*κ))
    (by ring) (by ring) (by ring) (by ring)).eq
  filter_upwards [j.gap,j.quotient] with t ht he
  rw [he]
  field_simp
  ring

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
