module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfResidual

/-! # Limits of the last differentiated quotient -/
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


lemma rate_limit (hd : Half τ ρ ψ α 0 (2*γ) (5*χ) (11*v/7))
    (hc : 11*κ*c₃=7*χ-4*c₀*γ-5*c₂*α) :
    Tendsto (fun t => rawNumerator c₀ c₁ c₂ c₃ (ρ t) (massTerm κ ρ ν t) (ψ t) κ α γ/
      (ρ t^3*(t-τ))) (𝓝[≠] τ) (𝓝 (15*v/7)) := by
  have hm := j.speed_half hd
  have hf := hm.cube.top
  have hg := hd.cube.top
  have h₁ := hm.cube.second
  have h₂ := hd.cube.second
  have h₃ := hm.top
  have h₄ := hd.top
  simp only [zero_mul,sub_zero] at hf hg h₁ h₂ h₃ h₄
  have hu := ((((hf.const_mul 2).add hg).const_mul c₀).add
    (((h₁.const_mul 3).add h₂).const_mul c₁)).add
    ((j.length.const_mul c₂).mul ((h₁.const_mul 4).add h₂))
  have hh := (h₃.add h₄).sub (j.second_small.mul (hu.add
    (((j.mass_limit.const_mul 5).add j.regular).const_mul c₃)))
  rw [zero_mul,sub_zero,show 4*v/7+11*v/7=15*v/7 by ring] at hh
  apply hh.congr'
  filter_upwards [j.gap,self_mem_nhdsWithin] with t ht he
  exact (flip_residual hc ht (sub_ne_zero.mpr (show t≠τ from he)) _ _).symm

lemma divisor_limit :
    Tendsto (fun t => 9*κ+ρ t*(4*massTerm κ ρ ν t+ψ t)+ρ t*ν t/(t-τ))
      (𝓝[≠] τ) (𝓝 (12*κ)) := by
  have h := ((j.length.mul ((j.mass_limit.const_mul 4).add j.regular)).const_add
    (9*κ)).add j.clock_speed
  rw [zero_mul,add_zero,show 9*κ+3*κ=12*κ by ring] at h
  exact h

end Arc

end Impact

end Tidal.LongRange

end ThreeBody.Space
