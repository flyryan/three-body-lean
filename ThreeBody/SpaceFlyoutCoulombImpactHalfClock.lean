module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfLimit

/-! # Physical-time derivative in the integrated radius clock -/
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


theorem weighted_clock (hf : Half τ ρ ψ α 0 (2*γ) (5*χ) (11*v/7))
    (ha : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α)
    (hd : 9*κ*c₂=3*γ-4*c₁*α) (hc : 11*κ*c₃=7*χ-4*c₀*γ-5*c₂*α) :
    Half τ ρ (clockTerm κ τ ρ ν) c₀ c₁ c₂ c₃ (5*v/(28*κ)) := by
  have hp := j.mu
  have ho : 0<12*κ := by positivity
  have hn : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u)-c₂*(ρ u^4*ν u)-c₃*(ρ u^5*ν u))
      (rawNumerator c₀ c₁ c₂ c₃ (ρ t) (massTerm κ ρ ν t) (ψ t) κ α γ) t := by
    filter_upwards [j.oct_rate ha hb hd,j.fifth_rate] with t ht hu
    exact ht.sub (hu.const_mul c₃)
  have hz : Tendsto
      (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u)-c₂*(ρ u^4*ν u)-c₃*(ρ u^5*ν u))
      (𝓝[≠] τ) (𝓝 0) := by
    simpa using (((((j.length.mul j.pairing_limit).sub ((nearby τ).const_mul (3*κ))).sub
      (((j.length.pow 2).mul j.pairing_limit).const_mul c₀)).sub
      (((j.length.pow 3).mul j.pairing_limit).const_mul c₁)).sub
      (((j.length.pow 4).mul j.pairing_limit).const_mul c₂)).sub
      (((j.length.pow 5).mul j.pairing_limit).const_mul c₃)
  have he : Tendsto (fun t => ρ t^4*ν t*(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((j.length.pow 4).mul j.pairing_limit).mul (nearby τ)
  have hg : ∀ᶠ t in 𝓝[≠] τ, ρ t^3*(t-τ)*(9*κ+ρ t*(4*massTerm κ ρ ν t+ψ t)
      +ρ t*ν t/(t-τ)) ≠ 0 := by
    filter_upwards [j.gap,self_mem_nhdsWithin,j.divisor_limit.eventually (lt_mem_nhds ho)]
      with t ht hu hv
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 ht.ne') (sub_ne_zero.mpr hu)) (ne_of_gt hv)
  have hh := (j.rate_limit (c₁:=c₁) hf hc).div j.divisor_limit ho.ne'
  rw [show 15*v/7/(12*κ)=5*v/(28*κ) by ring] at hh
  have hu := HasDerivAt.lhopital_zero_nhdsNE hn j.weighted_denominator hg hz he (hh.congr' (by
    filter_upwards with t
    simp only [Pi.div_apply,div_eq_mul_inv,mul_inv]
    ring))
  refine ⟨j.scales,hu.congr' ?_⟩
  filter_upwards [j.gap,j.moving,self_mem_nhdsWithin] with t ht hv hw
  have h₀ := sub_ne_zero.mpr (show t≠τ from hw)
  rw [clockTerm]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
