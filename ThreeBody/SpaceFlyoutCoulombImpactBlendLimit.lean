module

public import ThreeBody.SpaceFlyoutCoulombImpactDecompose

/-! # Limits of the remainders after the two arms are combined -/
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
open Flyout (left right)
open Multipole

lemma blend_limit (M : Masses) (g : ℝ → ℝ → ℝ)
    (h : ∀ k, ∃ a, Tendsto (fun t => g t k) (𝓝[≠] τ) (𝓝 a)) :
    ∃ z, Tendsto (fun t => Multipole.blend M (g t)) (𝓝[≠] τ) (𝓝 z) := by
  obtain ⟨_,h₁⟩ := h (-right M)
  obtain ⟨_,h₂⟩ := h (left M)
  exact ⟨_,((h₁.const_mul M.m₂).add (h₂.const_mul M.m₃)).const_mul (M.G*M.m₁)⟩

namespace Sight
variable (j : Sight M e D f τ d)
include j


lemma err0 :
    ∃ z, Tendsto (fun t => Multipole.blend M (error0 M f t)) (𝓝[≠] τ) (𝓝 z) :=
  blend_limit M _ (fun k => (j.arm_remainders k).1)

lemma err1 :
    ∃ z, Tendsto (fun t => Multipole.blend M (error1 M f t)) (𝓝[≠] τ) (𝓝 z) :=
  blend_limit M _ (fun k => (j.arm_remainders k).2.1)

lemma err2 :
    ∃ z, Tendsto (fun t => Multipole.blend M (error2 M f t)) (𝓝[≠] τ) (𝓝 z) :=
  blend_limit M _ (fun k => (j.arm_remainders k).2.2)

end Sight

namespace Twin
variable (l : Twin M e D f d D' f' w τ)
include l

lemma common_power (n : ℕ) :
    Tendsto (fun t => (lengthAt f t^(n+2)-lengthAt f' t^(n+2))/lengthAt f t^5)
      (𝓝[≠] τ) (𝓝 0) := by
  induction n with
  | zero =>
    have hh := l.gap_small.mul (l.ratio.const_add 1)
    rw [zero_mul] at hh
    apply hh.congr'
    filter_upwards [l.j.arc.gap] with t ht
    simp only [Nat.zero_add]
    field_simp
    ring
  | succ n ih =>
    have hh := (ih.mul l.k.length_zero).add (l.gap_small.mul (l.j.length_zero.pow (n+1)))
    rw [zero_mul,zero_mul,add_zero] at hh
    apply hh.congr'
    filter_upwards [l.j.arc.gap] with t ht
    rw [show n.succ+2=n+2+1 by omega]
    simp only [pow_succ]
    field_simp
    ring

lemma common_residual (n : ℕ) (ha : ∃ a, Tendsto p (𝓝[≠] τ) (𝓝 a))
    (hb : ∃ b, Tendsto q (𝓝[≠] τ) (𝓝 b)) :
    Tendsto (fun t => (lengthAt f t^(n+1)*p t-lengthAt f' t^(n+1)*q t)/lengthAt f t^n)
      (𝓝[≠] τ) (𝓝 0) := by
  obtain ⟨_,hp⟩ := ha
  obtain ⟨_,hq⟩ := hb
  have hh := (l.j.length_zero.mul hp).sub
    (((l.ratio.pow n).mul l.k.length_zero).mul hq)
  rw [zero_mul,mul_zero,zero_mul,sub_zero] at hh
  apply hh.congr'
  filter_upwards [l.j.arc.gap] with t ht
  rw [div_pow,pow_succ,pow_succ]
  field_simp

end Twin

end Impact

end Tidal.LongRange

end ThreeBody.Space
