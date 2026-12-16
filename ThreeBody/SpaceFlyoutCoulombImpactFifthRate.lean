module

public import ThreeBody.SpaceFlyoutCoulombImpactExteriorCubic

/-! # The angularly odd part of the radial speed and clock -/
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


lemma fifth_power :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^5) (5*ν t*ρ t^3) t := by
  filter_upwards [j.dr,j.gap] with t ht hp
  convert! ht.pow 5 using 1
  norm_num
  field_simp

lemma fifth_rate :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ρ u^5*ν u)
      (ρ t^4*(11*κ+ρ t*(5*massTerm κ ρ ν t+ψ t))) t := by
  filter_upwards [j.dr,j.dw,j.gap,j.mass_identity] with t ht hu hp he
  convert! (ht.pow 5).mul hu using 1
  norm_num
  field_simp
  linarith only [he]

theorem mass_oct (hf : Tendsto (fun t => (ψ t-α-2*γ*ρ t^2)/ρ t^3) (𝓝[≠] τ) (𝓝 (5*χ))) :
    Tendsto (fun t => (massTerm κ ρ ν t - α-γ*ρ t^2)/ρ t^3) (𝓝[≠] τ) (𝓝 (2*χ)) := by
  have ht : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => ν u^2-2*κ*ρ u-α*ρ u^2-γ*ρ u^4)
      (2*ν t*ψ t-α*(2*ν t)-γ*(4*ν t*ρ t^2)) t := by
    filter_upwards [j.mass_rate,j.square_rate,j.fourth_power] with t ht hu hv
    exact (ht.sub (hu.const_mul α)).sub (hv.const_mul γ)
  have hd : ∀ᶠ t in 𝓝[≠] τ, 5*ν t*ρ t^3 ≠ 0 := by
    filter_upwards [j.gap,j.moving] with t hp hv
    exact mul_ne_zero (mul_ne_zero (by norm_num) hv) (pow_ne_zero _ hp.ne')
  have hx : Tendsto (fun u => ν u^2-2*κ*ρ u-α*ρ u^2-γ*ρ u^4) (𝓝[≠] τ) (𝓝 0) := by
    simpa using (((j.pairing_limit.pow 2).sub
      (j.length.const_mul (2*κ))).sub ((j.length.pow 2).const_mul α)).sub
        ((j.length.pow 4).const_mul γ)
  have hl : Tendsto (fun t => (2*ν t*ψ t-α*(2*ν t)-γ*(4*ν t*ρ t^2))/(5*ν t*ρ t^3))
      (𝓝[≠] τ) (𝓝 (2*χ)) := by
    have hr := (hf.div_const 5).const_mul 2
    rw [mul_div_cancel_left₀ _ (by norm_num : (5:ℝ)≠0)] at hr
    apply hr.congr'
    filter_upwards [j.gap,j.moving] with t hp hv
    field_simp
    ring
  apply (HasDerivAt.lhopital_zero_nhdsNE ht j.fifth_power hd hx
    (by simpa using j.length.pow 5) hl).congr'
  filter_upwards [j.gap] with t hp
  rw [massTerm]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
