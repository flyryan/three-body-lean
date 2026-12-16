module

public import ThreeBody.SpaceFlyoutCoulombImpactInclinationRate

/-! # Quadratic expansions in physical time on a punctured interval -/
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

structure Time2 (τ : ℝ) (p : ℝ → ℝ) (a b c : ℝ) : Prop where
  term : Tendsto (fun t => (p t-a-b*(t-τ))/(t-τ)^2) (𝓝[≠] τ) (𝓝 c)


namespace Time2
variable (j : Time2 τ p a b c)
include j

lemma slope : Tendsto (fun t => (p t-a)/(t-τ)) (𝓝[≠] τ) (𝓝 b) := by
  have h := (j.term.mul (nearby τ)).add_const b
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := sub_ne_zero.mpr (show t≠τ from ht)
  field_simp
  ring

lemma value : Tendsto p (𝓝[≠] τ) (𝓝 a) := by
  have h := (j.slope.mul (nearby τ)).add_const a
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (show t≠τ from ht)),sub_add_cancel]

lemma diff (k : Time2 τ q a b v) :
    Tendsto (fun t => (p t-q t)/(t-τ)^2) (𝓝[≠] τ) (𝓝 (c-v)) := by
  apply (j.term.sub k.term).congr'
  filter_upwards with t
  ring

lemma add (k : Time2 τ q h r v) :
    Time2 τ (fun t => p t+q t) (a+h) (b+r) (c+v) := by
  refine ⟨(j.term.add k.term).congr' (Eventually.of_forall fun t => ?_)⟩
  ring

lemma sub (k : Time2 τ q h r v) :
    Time2 τ (fun t => p t-q t) (a-h) (b-r) (c-v) := by
  refine ⟨(j.term.sub k.term).congr' (Eventually.of_forall fun t => ?_)⟩
  ring

lemma mul (k : Time2 τ q h r v) :
    Time2 τ (fun t => p t*q t) (a*h) (a*r+b*h) (a*v+b*r+c*h) := by
  refine ⟨(((k.term.const_mul a).add (j.slope.mul k.slope)).add (j.term.mul_const h)).congr' ?_⟩
  filter_upwards with t
  simp only [div_eq_mul_inv,←inv_pow]
  ring

lemma scale (z : ℝ) : Time2 τ (fun t => z*p t) (z*a) (z*b) (z*c) := by
  refine ⟨(j.term.const_mul z).congr' (Eventually.of_forall fun t => ?_)⟩
  ring

lemma sq : Time2 τ (fun t => p t^2) (a^2) (2*a*b) (b^2+2*a*c) := by
  simpa only [pow_two, show 2*a*b=a*b+b*a by ring,
    show b*b+2*a*c=a*c+b*b+c*a by ring] using j.mul j

lemma simplify (ha : a=α) (hb : b=β) (hc : c=γ) : Time2 τ p α β γ := by
  rwa [←ha,←hb,←hc]

end Time2

end Impact

end Tidal.LongRange

end ThreeBody.Space
