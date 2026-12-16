module

public import ThreeBody.SpaceFlyoutCoulombImpactSizeScale

/-! # A balance obstruction to concealing one tidal mode -/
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

namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma from_force {n m : ℕ}
    (hs : Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/
      (lengthAt f t^n*(t-τ)^m)) (𝓝[≠] τ) (𝓝 0))
    (ha : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^n*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 a))
    (hb : Tendsto (fun t => (tidePart M f t-tidePart M f' t)/(lengthAt f t^n*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 b))
    (hc : Tendsto (fun t => (kineticPart M f t-kineticPart M f' t)/(lengthAt f t^n*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 c)) :
    Tendsto (fun t => (innerMass M*pairing f t-innerMass M*pairing f' t)/
      (lengthAt f t^n*(t-τ)^(m+1))) (𝓝[≠] τ) (𝓝 ((a+b-2*c)/(n*(2/3)+m+1))) := by
  refine l.j.arc.integrate_mixed n m ?_ l.core_diff ?_
  · simpa only [mul_zero,sub_self] using (l.j.arc.pairing_limit.const_mul (innerMass M)).sub
      (l.k.arc.pairing_limit.const_mul (innerMass M))
  have he := ((hs.add ha).add hb).sub (hc.const_mul 2)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards with t
  ring

theorem reaction {n m : ℕ}
    (hs : Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/
      (lengthAt f t^n*(t-τ)^(m+1))) (𝓝[≠] τ) (𝓝 0))
    (ha : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^n*(t-τ)^(m+1)))
      (𝓝[≠] τ) (𝓝 a))
    (hb : Tendsto (fun t => (tidePart M f t-tidePart M f' t)/(lengthAt f t^n*(t-τ)^(m+1)))
      (𝓝[≠] τ) (𝓝 b))
    (hc : Tendsto (fun t => (applied M f t-applied M f' t)/(lengthAt f t^n*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 c)) :
    9*a = (2*((a+b-2*(c/(n*(2/3)+m+1)))/(n*(2/3)+((m+1:ℕ):ℝ)+1)))/
      (n*(2/3)+((m+1+1:ℕ):ℝ)+1) := by
  have hr : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt (fun u => kineticPart M f u-kineticPart M f' u)
      (applied M f t-applied M f' t) t := by
    filter_upwards [l.j.kinetic_diff,l.k.kinetic_diff] with t ht hu
    exact ht.sub hu
  have hk := l.j.arc.integrate_mixed n m l.kinetic hr hc
  have hz : Tendsto (fun t => innerMass M*(lengthAt f t^2-lengthAt f' t^2))
      (𝓝[≠] τ) (𝓝 0) := by
    simpa using ((l.j.length_zero.pow 2).sub (l.k.length_zero.pow 2)).const_mul (innerMass M)
  have hh := (l.from_force hs ha hb hk).const_mul 2
  apply tendsto_nhds_unique (l.square_sensor hs ha)
  refine l.j.arc.integrate_mixed n (m+1+1) hz l.square_diff ?_
  simpa only [mul_div_assoc] using hh

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
