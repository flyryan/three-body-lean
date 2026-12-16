module

public import ThreeBody.SpaceFlyoutCoulombImpactOctRate

/-! # A cubic jet of the integrated inner clock -/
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


theorem jet_speed (hf : Tendsto (fun t => (ψ t-α-2*γ*ρ t^2)/ρ t^3) (𝓝[≠] τ) (𝓝 (5*χ))) :
    Jet3 τ ρ (massTerm κ ρ ν) α 0 γ (2*χ) :=
  ⟨j.scales,by simpa only [zero_mul,sub_zero] using j.mass_oct hf⟩

theorem jet_clock (hf : Tendsto (fun t => (ψ t-α-2*γ*ρ t^2)/ρ t^3) (𝓝[≠] τ) (𝓝 (5*χ)))
    (hc : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α)
    (hd : 9*κ*c₂=3*γ-4*c₁*α) :
    Jet3 τ ρ (clockTerm κ τ ρ ν) c₀ c₁ c₂ ((7*χ-4*c₀*γ-5*c₂*α)/(11*κ)) := by
  have hm := j.jet_speed hf
  have hp : Jet3 τ ρ ψ α 0 (2*γ) (5*χ) :=
    ⟨j.scales,by simpa only [zero_mul,sub_zero] using hf⟩
  have hr : Tendsto (fun t => 11*κ+ρ t*(5*massTerm κ ρ ν t+ψ t))
      (𝓝[≠] τ) (𝓝 (11*κ)) := by
    simpa using (j.length.mul ((j.mass_limit.const_mul 5).add j.regular)).const_add (11*κ)
  have ho : 0 < 11*κ := by have := j.mu; positivity
  have hg : ∀ᶠ t in 𝓝[≠] τ, ρ t^4*(11*κ+ρ t*(5*massTerm κ ρ ν t+ψ t)) ≠ 0 := by
    filter_upwards [hr.eventually (lt_mem_nhds ho),j.gap] with t ht hu
    exact mul_ne_zero (pow_ne_zero _ hu.ne') (ne_of_gt ht)
  have hy : Tendsto (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u)-c₂*(ρ u^4*ν u))
      (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((((j.length.mul j.pairing_limit).sub ((nearby τ).const_mul (3*κ))).sub
      (((j.length.pow 2).mul j.pairing_limit).const_mul c₀)).sub
      (((j.length.pow 3).mul j.pairing_limit).const_mul c₁)).sub
      (((j.length.pow 4).mul j.pairing_limit).const_mul c₂)
  have hz := ((((j.mass_oct hf |>.add hf).sub (((hm.second.const_mul 2).add hp.second).const_mul c₀)).sub
    ((j.length.const_mul c₁).mul ((hm.second.const_mul 3).add hp.second))).sub
    (((j.mass_limit.const_mul 4).add j.regular).const_mul c₂)).div hr ho.ne'
  rw [show (2*χ+5*χ-c₀*(2*γ+2*γ)-c₁*0*(3*γ+2*γ)-c₂*(4*α+α))=
    7*χ-4*c₀*γ-5*c₂*α by ring] at hz
  have hu : Tendsto (fun u => ρ u^5*ν u) (𝓝[≠] τ) (𝓝 0) := by
    simpa using (j.length.pow 5).mul j.pairing_limit
  have hlast := HasDerivAt.lhopital_zero_nhdsNE (j.oct_rate hc hb hd) j.fifth_rate
    hg hy hu (hz.congr' (by
      filter_upwards [j.gap] with t ht
      simp only [Pi.div_apply,zero_mul,sub_zero]
      exact (mul_div_mul_left _ _ (pow_ne_zero _ ht.ne')).symm))
  refine ⟨j.scales,hlast.congr' ?_⟩
  filter_upwards [j.gap,j.moving] with t ht hv
  rw [clockTerm]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
