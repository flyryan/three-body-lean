module

public import ThreeBody.SpaceFlyoutCoulombImpactHighRate

/-! # A second clock correction from regular tidal data -/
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

theorem clock_tide (hf : Tendsto (fun t => (ψ t-α)/ρ t^2) (𝓝[≠] τ) (𝓝 (2*γ)))
    (hc : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α) :
    Tendsto (fun t => (clockTerm κ τ ρ ν t - c₀ - c₁*ρ t)/ρ t^2) (𝓝[≠] τ)
      (𝓝 ((3*γ-4*c₁*α)/(9*κ))) := by
  have hm := j.mass_tide hf
  have hr : Tendsto (fun t => 9*κ+ρ t*(4*massTerm κ ρ ν t+ψ t)) (𝓝[≠] τ)
      (𝓝 (9*κ)) := by
    simpa using (j.length.mul ((j.mass_limit.const_mul 4).add j.regular)).const_add (9*κ)
  have ho : 0 < 9*κ := by have := j.mu; positivity
  have hg : ∀ᶠ t in 𝓝[≠] τ, ρ t^3*(9*κ+ρ t*(4*massTerm κ ρ ν t+ψ t)) ≠ 0 := by
    filter_upwards [hr.eventually (lt_mem_nhds ho),j.gap] with t ht hp
    exact mul_ne_zero (pow_ne_zero _ hp.ne') (ne_of_gt ht)
  have hy : Tendsto (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u))
      (𝓝[≠] τ) (𝓝 0) := by
    simpa using (((j.length.mul j.pairing_limit).sub ((nearby τ).const_mul (3*κ))).sub
      (((j.length.pow 2).mul j.pairing_limit).const_mul c₀)).sub
      (((j.length.pow 3).mul j.pairing_limit).const_mul c₁)
  have hd : Tendsto (fun u => ρ u^4*ν u) (𝓝[≠] τ) (𝓝 0) := by
    simpa using (j.length.pow 4).mul j.pairing_limit
  have hz := (((hm.add hf).sub ((j.length.const_mul c₀).mul ((hm.const_mul 2).add hf))).sub
    (((j.mass_limit.const_mul 3).add j.regular).const_mul c₁)).div hr ho.ne'
  rw [show γ+2*γ-c₀*0*(2*γ+2*γ)-c₁*(3*α+α)=3*γ-4*c₁*α by ring] at hz
  have hlast := HasDerivAt.lhopital_zero_nhdsNE (j.tidal_rate hc hb) j.fourth_rate
    hg hy hd (hz.congr' (by
      filter_upwards [j.gap] with t hp
      exact (mul_div_mul_left _ _ (pow_ne_zero _ hp.ne')).symm))
  apply hlast.congr'
  filter_upwards [j.gap,j.moving] with t hp hv
  rw [clockTerm]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
