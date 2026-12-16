module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfWork

/-! # The time-odd correction in the virial equation and the radial speed -/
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

theorem Sight.virial_jet (j : Sight M e D f τ d) :
    Half τ (lengthAt f) (remainder M e f) (2*instant M e f τ) 0
      (2*tide M (jacobi M f τ) d) (5*octupole M (jacobi M f τ) d)
      (11*tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d/7) := by
  have hh : Half τ (lengthAt f) (Detection.effect M f) 0 0
      (tide M (jacobi M f τ) d) (3*octupole M (jacobi M f τ) d)
      (tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d) :=
    ⟨j.arc.scales,by simpa only [sub_zero,zero_mul] using j.effect_rate⟩
  apply ((j.energy_jet.scale 2).add hh).simplify <;> ring

theorem Arc.speed_half (j : Arc κ α τ ρ ν ψ)
    (hd : Half τ ρ ψ α 0 (2*γ) (5*χ) (11*v/7)) :
    Half τ ρ (massTerm κ ρ ν) α 0 γ (2*χ) (4*v/7) := by
  have he : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => ν u^2-2*κ*ρ u-α*ρ u^2-γ*ρ u^4-2*χ*ρ u^5)
      (2*ν t*(ψ t-α-2*γ*ρ t^2-5*χ*ρ t^3)) t := by
    filter_upwards [j.mass_rate,j.square_rate,j.fourth_power,j.fifth_power] with t ht hu hv hw
    convert! ((ht.sub (hu.const_mul α)).sub (hv.const_mul γ)).sub (hw.const_mul (2*χ)) using 1
    ring
  have hz : Tendsto (fun u => ν u^2-2*κ*ρ u-α*ρ u^2-γ*ρ u^4-2*χ*ρ u^5)
      (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((((j.pairing_limit.pow 2).sub
      (j.length.const_mul (2*κ))).sub ((j.length.pow 2).const_mul α)).sub
        ((j.length.pow 4).const_mul γ)).sub ((j.length.pow 5).const_mul (2*χ))
  have ha : Tendsto (fun t => (2*ν t*(ψ t-α-2*γ*ρ t^2-5*χ*ρ t^3))/((t-τ)*ν t*ρ t^2))
      (𝓝[≠] τ) (𝓝 (2*(11*v/7))) := by
    apply (hd.top.const_mul 2).congr'
    filter_upwards [j.moving,j.gap,self_mem_nhdsWithin] with t ht hu hv
    have h₀ := sub_ne_zero.mpr (show t≠τ from hv)
    rw [zero_mul,sub_zero]
    field_simp
  have h := j.weighted_impulse 2 hz he ha
  rw [show 2*(2*(11*v/7))/(2*(↑(2:ℕ):ℝ)+7)=4*v/7 by push_cast;ring] at h
  refine ⟨j.scales,h.congr' ?_⟩
  filter_upwards [j.gap,self_mem_nhdsWithin] with t ht hu
  have h₀ := sub_ne_zero.mpr (show t≠τ from hu)
  rw [massTerm,zero_mul,sub_zero]
  norm_num
  field_simp

end Impact

end Tidal.LongRange

end ThreeBody.Space
