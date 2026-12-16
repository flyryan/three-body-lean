module

public import ThreeBody.SpaceFlyoutCoulombImpactTwin

/-! # Recovering the size of the pair at finer orders -/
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

lemma gram : OuterGram (jacobi M f τ) (deriv (jacobi M f) τ)
    (jacobi M f' τ) (deriv (jacobi M f') τ) :=
  (l.same.eight.seven.fixed l.j l.k).1

lemma kinetic :
    Tendsto (fun t => kineticPart M f t-kineticPart M f' t) (𝓝[≠] τ) (𝓝 0) := by
  have hh (g : ℝ → Triple3) (S : Set ℝ) (h : Site M e S g τ) :
      Tendsto (kineticPart M g) (𝓝[≠] τ) (𝓝 (outerMass M*(‖deriv (jacobi M g) τ‖^2/2))) :=
    ((((Ejection.spectator_law h.flight h.here h.separate).continuousAt.norm.pow 2).div_const 2
      |>.const_mul _).tendsto.mono_left nhdsWithin_le_nhds)
  simpa only [l.gram.ny,sub_self] using! (hh f D l.j.toSite).sub (hh f' D' l.k.toSite)

lemma decay :
    Tendsto (fun t => sensor (inertiaAt M f) t-sensor (inertiaAt M f') t) (𝓝[≠] τ) (𝓝 0) := by
  have hh := l.acceleration.mul ((l.j.arc.length.pow 2).mul ((nearby τ).pow 2))
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap,self_mem_nhdsWithin] with t ht hw
  exact div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 ht.ne')
    (pow_ne_zero 2 (sub_ne_zero.mpr hw)))

lemma balance :
    ∀ᶠ t in 𝓝[≠] τ, fieldPart M f t-fieldPart M f' t -
      (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t) =
        binding M*(lengthAt f t-lengthAt f' t)/(lengthAt f t*lengthAt f' t) := by
  filter_upwards [l.j.measured,l.k.measured,l.j.arc.gap,l.k.arc.gap] with t ht hu hv hw
  rw [ht,hu,exteriorDatum,exteriorDatum,fieldPart,fieldPart]
  field_simp
  ring

lemma ratio :
    Tendsto (fun t => lengthAt f' t/lengthAt f t) (𝓝[≠] τ) (𝓝 1) := by
  have hp := binding_pos M
  have hh := (((l.k.regular_part.tendsto.sub l.j.regular_part.tendsto).mono_left
    (nhdsWithin_le_nhds (s:={τ}ᶜ))).add l.decay).mul
    (l.k.arc.length.div_const (binding M))
  rw [zero_div,mul_zero] at hh
  have h₁ := hh.add_const 1
  rw [zero_add] at h₁
  apply h₁.congr'
  filter_upwards [l.j.measured,l.k.measured,l.j.arc.gap,l.k.arc.gap] with t ht hu hv hw
  rw [ht,hu]
  field_simp
  ring

lemma scale_size {n m : ℕ}
    (h : Tendsto (fun t => (fieldPart M f t-fieldPart M f' t-
      (sensor (inertiaAt M f) t-sensor (inertiaAt M f') t))/(lengthAt f t^n*(t-τ)^m))
        (𝓝[≠] τ) (𝓝 a)) :
    Tendsto (fun t => (lengthAt f t-lengthAt f' t)/(lengthAt f t^(n+2)*(t-τ)^m))
      (𝓝[≠] τ) (𝓝 (a/binding M)) := by
  have hh := (h.mul l.ratio).div_const (binding M)
  rw [mul_one] at hh
  have hp := binding_pos M
  apply hh.congr'
  filter_upwards [l.balance,l.j.arc.gap,l.k.arc.gap] with t ht hu hv
  rw [ht,pow_add]
  field_simp

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
