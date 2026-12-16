module

public import ThreeBody.SpaceFlyoutCoulombImpactHalf

/-! # Products of fractional jets and the physical-time dependence of the inner energy -/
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

lemma Half.mul (j : Half τ ρ p a b c r v) (k : Half τ ρ q α β γ δ ξ) :
    Half τ ρ (fun t => p t*q t) (a*α) (a*β+b*α) (a*γ+c*α+b*β)
      (a*δ+r*α+c*β+b*γ) (a*ξ+v*α) := by
  have hz := ((j.cube.second.mul k.cube.second).add
    (j.cube.top.mul_const β)).add (k.cube.top.const_mul b)
  have hh := ((k.top.const_mul a).add (j.top.mul_const α)).add (hz.mul j.scales.second)
  rw [mul_zero,add_zero] at hh
  refine ⟨j.scales,hh.congr' ?_⟩
  filter_upwards [j.scales.gap,self_mem_nhdsWithin] with t ht hu
  have he := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma Arc.energy_jet (j : Arc κ α τ ρ ν ψ) (hp : Tendsto p (𝓝[≠] τ) (𝓝 a))
    (hd : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt p (q t) t)
    (hq : Tendsto (fun t => (q t/ν t-γ-3*χ*ρ t)/(t-τ)) (𝓝[≠] τ) (𝓝 v)) :
    Half τ ρ p a 0 (γ/2) χ (2*v/7) := by
  have he : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
      (fun u => p u-a-γ/2*ρ u^2-χ*ρ u^3)
      (q t-γ/2*(2*ν t)-χ*(3*ν t*ρ t)) t := by
    filter_upwards [hd,j.square_rate,j.cube_rate] with t ht hu hv
    exact ((ht.sub_const a).sub (hu.const_mul _)).sub (hv.const_mul _)
  have hz : Tendsto (fun u => p u-a-γ/2*ρ u^2-χ*ρ u^3) (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((hp.sub_const a).sub ((j.length.pow 2).const_mul (γ/2))).sub
      ((j.length.pow 3).const_mul χ)
  have ha : Tendsto (fun t => (q t-γ/2*(2*ν t)-χ*(3*ν t*ρ t))/((t-τ)*ν t*ρ t^0))
      (𝓝[≠] τ) (𝓝 v) := by
    apply hq.congr'
    filter_upwards [j.moving,self_mem_nhdsWithin] with t ht hu
    have h₀ := sub_ne_zero.mpr (show t≠τ from hu)
    field_simp
  refine ⟨j.scales,?_⟩
  simpa using j.weighted_impulse 0 hz he ha

theorem Sight.energy_jet (j : Sight M e D f τ d) :
    Half τ (lengthAt f) (instant M e f) (instant M e f τ) 0
      (tide M (jacobi M f τ) d/2) (octupole M (jacobi M f τ) d)
      (2*tideRate M (jacobi M f τ) (deriv (jacobi M f) τ) d/7) := by
  refine j.arc.energy_jet (j.energy.tendsto.mono_left nhdsWithin_le_nhds) ?_ j.power_rate
  exact j.vicinity.mono fun _ ht => Shooting.Slow.energy_rate j.flight ht.1 ht.2.2.1

end Impact

end Tidal.LongRange

end ThreeBody.Space
