module

public import ThreeBody.SpaceFlyoutCoulombImpactPairRatio

/-! # Two independent expressions for a gap discrepancy -/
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

lemma from_sensor {n m : ℕ}
    (hp : Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/
      (lengthAt f t^n*(t-τ)^m)) (𝓝[≠] τ) (𝓝 0))
    (h : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^n*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => (lengthAt f t-lengthAt f' t)/(lengthAt f t^(n+2)*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 (a/binding M)) := by
  apply l.scale_size
  simpa only [sub_div,sub_zero] using h.sub hp

lemma square_sensor {n m : ℕ}
    (hp : Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/
      (lengthAt f t^n*(t-τ)^m)) (𝓝[≠] τ) (𝓝 0))
    (h : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/(lengthAt f t^n*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => (innerMass M*(lengthAt f t^2-lengthAt f' t^2))/
      (lengthAt f t^n*(t-τ)^(m+2))) (𝓝[≠] τ) (𝓝 (9*a)) := by
  have hk := gm_pos M
  have hh := (((l.from_sensor hp h).mul (l.ratio.const_add 1)).const_mul (innerMass M)).div
    l.j.arc.first_clock (by positivity)
  rw [show innerMass M*(a/binding M*(1+1))/(2/(9*gm M))=9*a by
    have hm := binding_pos M
    rw [←Channel.mass_identity M]
    field_simp; ring] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hv
  have he := sub_ne_zero.mpr (show t≠τ from hv)
  rw [Pi.div_apply,pow_add,pow_add]
  field_simp
  ring

lemma core_diff : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
    (fun u => innerMass M*pairing f u-innerMass M*pairing f' u)
    (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t+
      (fieldPart M f t-fieldPart M f' t)+(tidePart M f t-tidePart M f' t)-
      2*(kineticPart M f t-kineticPart M f' t)) t := by
  filter_upwards [l.j.core_diff,l.k.core_diff] with t ht hu
  convert! ht.sub hu using 1
  ring

lemma square_diff : ∀ᶠ t in 𝓝[≠] τ, HasDerivAt
    (fun u => innerMass M*(lengthAt f u^2-lengthAt f' u^2))
    (2*(innerMass M*pairing f t-innerMass M*pairing f' t)) t := by
  filter_upwards [l.j.arc.square_rate,l.k.arc.square_rate] with t ht hu
  convert! (ht.sub hu).const_mul (innerMass M) using 1
  ring

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
