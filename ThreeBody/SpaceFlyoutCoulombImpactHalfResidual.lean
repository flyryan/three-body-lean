module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfMass

/-! # Exact residual after subtracting the cubic radial clock -/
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

def rawNumerator (c₀ c₁ c₂ c₃ r x y κ α γ : ℝ) :=
  r^4*(((x-α-γ*r^2)/r^3+(y-α-2*γ*r^2)/r^3)
      -c₀*(2*((x-α)/r^2)+(y-α)/r^2)
      -c₁*r*(3*((x-α)/r^2)+(y-α)/r^2)
      -c₂*(4*x+y))-c₃*(r^4*(11*κ+r*(5*x+y)))

lemma flip_residual (hc : 11*κ*c₃=7*χ-4*c₀*γ-5*c₂*α)
    (hr : 0 < r) (hu : u ≠ 0) (x y : ℝ) :
    rawNumerator c₀ c₁ c₂ c₃ r x y κ α γ/(r^3*u) =
      (x-α-γ*r^2-2*χ*r^3)/(r^2*u)+(y-α-2*γ*r^2-5*χ*r^3)/(r^2*u)
      - r^2/u*(c₀*(2*((x-α-γ*r^2)/r^3)+(y-α-2*γ*r^2)/r^3)+
               c₁*(3*((x-α)/r^2)+(y-α)/r^2)+
               c₂*r*(4*((x-α)/r^2)+(y-α)/r^2)+c₃*(5*x+y)) := by
  rw [rawNumerator]
  field_simp
  linear_combination -r^3*hc

lemma Arc.weighted_denominator (j : Arc κ α τ ρ ν ψ) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^4*ν u*(u-τ))
      (ρ t^3*(t-τ)*(9*κ+ρ t*(4*massTerm κ ρ ν t+ψ t)+ρ t*ν t/(t-τ))) t := by
  filter_upwards [j.fourth_rate,self_mem_nhdsWithin] with t ht hu
  have h₀ := sub_ne_zero.mpr (show t≠τ from hu)
  convert! ht.mul ((hasDerivAt_id' t).sub_const τ) using 1
  field_simp

end Impact

end Tidal.LongRange

end ThreeBody.Space
