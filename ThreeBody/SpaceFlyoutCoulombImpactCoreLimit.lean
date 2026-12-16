module

public import ThreeBody.SpaceFlyoutCoulombImpactReaction

/-! # The first common asymptotic scale for two sites -/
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

lemma compare {n : ℕ} (h : Tendsto (fun t => p t/lengthAt f t^n) (𝓝[≠] τ) (𝓝 a))
    (k : Tendsto (fun t => q t/lengthAt f' t^n) (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => (p t-q t)/lengthAt f t^n) (𝓝[≠] τ) (𝓝 0) := by
  have hh := h.sub (k.mul (l.ratio.pow n))
  rw [one_pow,mul_one,sub_self] at hh
  apply hh.congr'
  filter_upwards [l.k.arc.gap] with t ht
  rw [div_pow,div_mul_div_cancel₀ (pow_pos ht n).ne',sub_div]

lemma small_sensor :
    Tendsto (fun t => (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t)/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 0) := by
  have hh := l.acceleration.mul ((nearby τ).pow 2)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [←div_div,div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (show t≠τ from ht)))]

lemma field_silent : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/lengthAt f t^2)
    (𝓝[≠] τ) (𝓝 0) := by
  have hm := l.same.eight.seven
  have h₁ := l.j.exterior_jet.cube.second
  have h₂ := l.k.exterior_jet.cube.second
  rw [←(hm.fixed l.j l.k).2.2] at h₂
  have he := l.j.exterior_at.trans (by rw [l.k.exterior_at,l.gram.nx] : _ = exterior M (f' τ))
  apply (l.compare h₁ h₂).congr'
  filter_upwards with t
  simp only [rateOf,he,hm.rate,hm.size,exteriorDatum,fieldPart]
  ring

lemma residual_silent :
    Tendsto (fun t => (remainder M e f t-remainder M e f' t)/lengthAt f t^2)
      (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨_,hi,hu⟩ := l.same.eight.seven.fixed l.j l.k
  have h₂ := l.k.virial_jet.cube.second
  rw [←hu] at h₂
  have he := mul_left_cancel₀ (inner_pos M).ne' hi
  apply (l.compare l.j.virial_jet.cube.second h₂).congr'
  filter_upwards with t
  simp only [he]
  ring

lemma gap_small : Tendsto (fun t => (lengthAt f t-lengthAt f' t)/lengthAt f t^4)
    (𝓝[≠] τ) (𝓝 0) := by
  simpa using l.from_sensor (m:=0) (n:=2) (by simpa using l.small_sensor)
    (by simpa using l.field_silent : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t)/
      (lengthAt f t^2*(t-τ)^0)) (𝓝[≠] τ) (𝓝 0))

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
