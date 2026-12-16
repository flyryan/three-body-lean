module

public import ThreeBody.SpaceFlyoutCoulombImpactRemainder

/-! # A two-sided expansion through the first odd order in ordinary physical time -/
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

theorem correction (hf : Tendsto (fun t => (ψ t-α)/(t-τ)) (𝓝[≠] τ) (𝓝 0))
    (hc : 5*κ*c₀=2*α) (hb : 7*κ*c₁= -3*c₀*α) :
    Tendsto (fun t => (clockTerm κ τ ρ ν t - c₀ - c₁*ρ t)/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  have hm := j.mass_flat hf
  have hr := j.clock_speed.add j.clock_base
  have ho : 0 < 3*κ+5*κ := by have := j.mu; positivity
  have hh := hr.eventually (lt_mem_nhds ho)
  have hg : ∀ᶠ t in 𝓝[≠] τ,
      (t-τ)*ρ t*(ρ t*ν t/(t-τ)+(5*κ+ρ t*(2*massTerm κ ρ ν t+ψ t))) ≠ 0 := by
    filter_upwards [hh,j.gap,eventually_mem_nhdsWithin] with t ht hp hu
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (show t≠τ from hu)) hp.ne') (ne_of_gt ht)
  have hy : Tendsto (fun u => ρ u*ν u-3*κ*(u-τ)-c₀*(ρ u^2*ν u)-c₁*(ρ u^3*ν u))
      (𝓝[≠] τ) (𝓝 0) := by
    simpa using (((j.length.mul j.pairing_limit).sub ((nearby τ).const_mul (3*κ))).sub
      (((j.length.pow 2).mul j.pairing_limit).const_mul c₀)).sub
      (((j.length.pow 3).mul j.pairing_limit).const_mul c₁)
  have hd : Tendsto (fun u => (u-τ)*(ρ u^2*ν u)) (𝓝[≠] τ) (𝓝 0) := by
    simpa using (nearby τ).mul ((j.length.pow 2).mul j.pairing_limit)
  have hz := (((hm.add hf).sub ((j.length.const_mul c₀).mul ((hm.const_mul 2).add hf))).sub
    ((j.second_small.const_mul c₁).mul ((j.mass_limit.const_mul 3).add j.regular))).div hr ho.ne'
  have hlast := HasDerivAt.lhopital_zero_nhdsNE (j.cleaned_rate hc hb) j.normalized_rate
    hg hy hd (hz.congr' (by
      filter_upwards [j.gap,eventually_mem_nhdsWithin] with t hp hu
      exact (mul_div_mul_left _ _ (mul_ne_zero (sub_ne_zero.mpr (show t≠τ from hu)) hp.ne')).symm))
  simp only [mul_zero,zero_mul,zero_add,sub_zero,zero_div] at hlast
  apply hlast.congr'
  filter_upwards [j.gap,j.moving,eventually_mem_nhdsWithin] with t hp hv hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  rw [clockTerm]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
