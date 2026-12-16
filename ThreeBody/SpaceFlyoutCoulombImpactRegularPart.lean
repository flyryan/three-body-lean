module

public import ThreeBody.SpaceFlyoutCoulombImpactLocalTime

/-! # The singular inner speed after subtracting its first two terms -/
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

lemma scaled_square :
    ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => (u-τ)*ρ u^2)
      (ρ t^2*(1+2*((t-τ)*ν t/ρ t^2))) t := by
  filter_upwards [j.square_rate,j.gap] with t ht hp
  convert! (((hasDerivAt_id' t).sub_const τ).mul ht) using 1
  field_simp

theorem mass_flat (hf : Tendsto (fun t => (ψ t-α)/(t-τ)) (𝓝[≠] τ) (𝓝 0)) :
    Tendsto (fun t => (massTerm κ ρ ν t-α)/(t-τ)) (𝓝[≠] τ) (𝓝 0) := by
  have hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ν u^2-2*κ*ρ u-α*ρ u^2) (2*ν t*(ψ t-α)) t := by
    filter_upwards [j.mass_rate,j.square_rate] with t h₁ h₂
    convert! h₁.sub (h₂.const_mul α) using 1
    ring
  have hq := (j.relative_speed.const_mul 2).const_add 1
  have hp : 0 < (1+2*(2/3) : ℝ) := by norm_num
  have h₀ : Tendsto (fun t => ν t^2-2*κ*ρ t-α*ρ t^2) (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((j.pairing_limit.pow 2).sub
      (j.length.const_mul (2*κ))).sub ((j.length.pow 2).const_mul α)
  have h₁ : Tendsto (fun t => (t-τ)*ρ t^2) (𝓝[≠] τ) (𝓝 0) := by
    simpa using (nearby τ).mul (j.length.pow 2)
  have hpos : ∀ᶠ t in 𝓝[≠] τ, ρ t^2*(1+2*((t-τ)*ν t/ρ t^2)) ≠ 0 := by
    filter_upwards [j.gap,hq.eventually (lt_mem_nhds hp)] with t hx hu
    exact (mul_pos (sq_pos_of_pos hx) hu).ne'
  have h₂ : Tendsto (fun t => 2*ν t*(ψ t-α)/(ρ t^2*(1+2*((t-τ)*ν t/ρ t^2))))
      (𝓝[≠] τ) (𝓝 0) := by
    have hi := (((j.relative_speed.const_mul 2).mul hf).div hq hp.ne')
    rw [mul_zero,zero_div] at hi
    apply hi.congr'
    filter_upwards [j.gap,hq.eventually (lt_mem_nhds hp),eventually_mem_nhdsWithin] with t hr hh hu
    have hn := sub_ne_zero.mpr (show t≠τ from hu)
    change 2*((t-τ)*ν t/ρ t^2)*((ψ t-α)/(t-τ)) / _ = _
    rw [←mul_div_assoc,←mul_div_assoc]
    field_simp
  apply (HasDerivAt.lhopital_zero_nhdsNE hd j.scaled_square hpos h₀ h₁ h₂).congr'
  filter_upwards [j.gap,eventually_mem_nhdsWithin] with t hr hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  rw [massTerm]
  field_simp

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
