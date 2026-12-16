module

public import ThreeBody.SpaceFlyoutCoulombImpactJet

/-! # Removing the first three coefficients of the radius clock -/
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


lemma oct_rate (hc : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α)
    (hd : 9*κ*c₂ = 3*γ-4*c₁*α) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u)-c₂*(ρ u^4*ν u))
      (ρ t^4*(((massTerm κ ρ ν t-α-γ*ρ t^2)/ρ t^3+(ψ t-α-2*γ*ρ t^2)/ρ t^3)
        -c₀*(2*((massTerm κ ρ ν t-α)/ρ t^2)+(ψ t-α)/ρ t^2)
        -c₁*ρ t*(3*((massTerm κ ρ ν t-α)/ρ t^2)+(ψ t-α)/ρ t^2)
        -c₂*(4*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.tidal_rate hc hb,j.fourth_rate,j.gap] with t ht hu hp
  convert! ht.sub (hu.const_mul c₂) using 1
  have he (x y : ℝ) : (x-α-y*ρ t^2)/ρ t^3=((x-α)/ρ t^2-y)/ρ t := by
    field_simp
  rw [he _ γ,he _ (2*γ)]
  have hx : ρ t^2*((massTerm κ ρ ν t-α)/ρ t^2) = massTerm κ ρ ν t-α :=
    mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')
  have hy : ρ t^2*((ψ t-α)/ρ t^2) = ψ t-α := mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')
  generalize (massTerm κ ρ ν t-α)/ρ t^2 = A at hx ⊢
  generalize (ψ t-α)/ρ t^2 = B at hy ⊢
  field_simp
  linear_combination hd - c₁*(3*hx+hy)

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
