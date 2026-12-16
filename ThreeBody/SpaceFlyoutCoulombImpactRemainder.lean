module

public import ThreeBody.SpaceFlyoutCoulombImpactRegularPart

/-! # Cancelling two singular terms of the binary clock -/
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

lemma third_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^3*ν u)
      (ρ t^2*(7*κ+ρ t*(3*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.dr,j.dw,j.gap,j.mass_identity] with t ht hu hp he
  convert! (ht.pow 3).mul hu using 1
  norm_num
  field_simp
  linarith only [he]

lemma normalized_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => (u-τ)*(ρ u^2*ν u))
      ((t-τ)*ρ t*(ρ t*ν t/(t-τ)+(5*κ+ρ t*(2*massTerm κ ρ ν t+ψ t)))) t := by
  filter_upwards [j.second_rate,eventually_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  convert! (((hasDerivAt_id' t).sub_const τ).mul ht) using 1
  field_simp

lemma cleaned_rate (hc : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α) :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u))
      ((t-τ)*ρ t*(((massTerm κ ρ ν t-α)/(t-τ)+(ψ t-α)/(t-τ))
        -c₀*ρ t*(2*((massTerm κ ρ ν t-α)/(t-τ))+(ψ t-α)/(t-τ))
        -c₁*(ρ t^2/(t-τ))*(3*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.main_rate,j.second_rate,j.third_rate,eventually_mem_nhdsWithin]
    with t ht hs hr hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  convert! (ht.sub (hs.const_mul c₀)).sub (hr.const_mul c₁) using 1
  have hx : (t-τ)*((massTerm κ ρ ν t-α)/(t-τ)) = massTerm κ ρ ν t-α := mul_div_cancel₀ _ hn
  have hy : (t-τ)*((ψ t-α)/(t-τ)) = ψ t-α := mul_div_cancel₀ _ hn
  have hz : (t-τ)*(ρ t^2/(t-τ)) = ρ t^2 := mul_div_cancel₀ _ hn
  linear_combination ρ t*(hc + ρ t*hb + (1-2*c₀*ρ t)*hx +
    (1-c₀*ρ t)*hy - c₁*(3*massTerm κ ρ ν t+ψ t)*hz)

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
