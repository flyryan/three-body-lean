module

public import ThreeBody.SpaceFlyoutCoulombImpactReconstruct

/-! # Control at the fractional scale between the gap and its square -/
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

/-- Continuity with variations negligible compared with time divided by gap. -/
structure Gentle (τ : ℝ) (ρ p : ℝ → ℝ) (a : ℝ) : Prop where
  value : Tendsto p (𝓝[≠] τ) (𝓝 a)
  flat : Tendsto (fun t => ρ t/(t-τ)*(p t-a)) (𝓝[≠] τ) (𝓝 0)

namespace Gentle
variable (j : Gentle τ ρ p a)
include j

lemma eq (he : p =ᶠ[𝓝[≠] τ] q) : Gentle τ ρ q a :=
  ⟨j.value.congr' he,j.flat.congr' (he.mono fun _ ht => by rw [ht])⟩

lemma add (k : Gentle τ ρ q b) : Gentle τ ρ (fun t => p t+q t) (a+b) := by
  refine ⟨j.value.add k.value,?_⟩
  have h := j.flat.add k.flat
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun t => by ring)

lemma sub (k : Gentle τ ρ q b) : Gentle τ ρ (fun t => p t-q t) (a-b) := by
  refine ⟨j.value.sub k.value,?_⟩
  have h := j.flat.sub k.flat
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun t => by ring)

lemma mul (k : Gentle τ ρ q b) : Gentle τ ρ (fun t => p t*q t) (a*b) := by
  refine ⟨j.value.mul k.value,?_⟩
  have h := (j.flat.mul k.value).add (k.flat.const_mul a)
  rw [zero_mul,mul_zero,add_zero] at h
  exact h.congr' (Eventually.of_forall fun t => by ring)

lemma div (k : Gentle τ ρ q b) (hb : 0 < b) :
    Gentle τ ρ (fun t => p t/q t) (a/b) := by
  refine ⟨j.value.div k.value hb.ne',?_⟩
  have h := ((j.flat.mul_const b).sub (k.flat.const_mul a)).div
    (k.value.mul_const b) (mul_pos hb hb).ne'
  rw [zero_mul,mul_zero,sub_zero,zero_div] at h
  apply h.congr'
  filter_upwards [k.value.eventually (lt_mem_nhds hb)] with t ht
  change 0 < q t at ht
  simp only [Pi.div_apply]
  field_simp
  ring

omit j in
lemma fixed (τ : ℝ) (ρ : ℝ → ℝ) (b : ℝ) : Gentle τ ρ (fun _ => b) b :=
  ⟨tendsto_const_nhds,by simp⟩

lemma pow (n : ℕ) : Gentle τ ρ (fun t => p t^n) (a^n) := by
  induction n with
  | zero => simpa using fixed τ ρ 1
  | succ n ih => simpa only [pow_succ] using ih.mul j

omit j in
lemma gap (h : Scales τ ρ) : Gentle τ ρ ρ 0 := by
  refine ⟨h.length,h.second.congr' <| Eventually.of_forall fun t => ?_⟩
  ring

omit j in
lemma slope (h : Scales τ ρ) (hv : Tendsto p (𝓝[≠] τ) (𝓝 a))
    (hd : Tendsto (fun t => (p t-a)/(t-τ)) (𝓝[≠] τ) (𝓝 v)) :
    Gentle τ ρ p a := by
  have hh := h.length.mul hd
  rw [zero_mul] at hh
  exact ⟨hv,hh.congr' (Eventually.of_forall fun t => by ring)⟩

omit j in
lemma root (k : Gentle τ ρ (fun t => q t^2) (b^2)) (hb : 0 < b)
    (he : Tendsto q (𝓝[≠] τ) (𝓝 b)) : Gentle τ ρ q b := by
  have hh := k.flat.div (he.add_const b) (add_pos hb hb).ne'
  rw [zero_div] at hh
  refine ⟨he,hh.congr' ?_⟩
  filter_upwards [he.eventually (lt_mem_nhds hb)] with t ht
  change 0 < q t at ht
  simp only [Pi.div_apply]
  field_simp
  ring

end Gentle

end Impact

end Tidal.LongRange

end ThreeBody.Space
