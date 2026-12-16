module

public import ThreeBody.SpaceFlyoutCoulombImpactClockCorrection

/-! # Rules for retaining the length and physical-time terms in the same expansion -/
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
/-- Ordered scales at a contact. The length dominates time and its
square is negligible relative to time. -/
structure Scales (τ : ℝ) (ρ : ℝ → ℝ) : Prop where
  gap : ∀ᶠ t in 𝓝[≠] τ, 0 < ρ t
  length : Tendsto ρ (𝓝[≠] τ) (𝓝 0)
  first : Tendsto (fun t => (t-τ)/ρ t) (𝓝[≠] τ) (𝓝 0)
  second : Tendsto (fun t => ρ t^2/(t-τ)) (𝓝[≠] τ) (𝓝 0)

lemma Arc.scales (j : Arc κ α τ ρ ν ψ) : Scales τ ρ :=
  ⟨j.gap,j.length,j.first_small,j.second_small⟩

/-- p(t) = a + b ρ(t) + c (t-τ) + o(t-τ). -/
structure Expansion (τ : ℝ) (ρ p : ℝ → ℝ) (a b c : ℝ) : Prop where
  scales : Scales τ ρ
  last : Tendsto (fun t => (p t-a-b*ρ t)/(t-τ)) (𝓝[≠] τ) (𝓝 c)

namespace Expansion
variable (j : Expansion τ ρ p a b c)
include j

lemma middle : Tendsto (fun t => (p t-a)/ρ t) (𝓝[≠] τ) (𝓝 b) := by
  have h := (j.last.mul j.scales.first).add_const b
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [j.scales.gap,eventually_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma value : Tendsto p (𝓝[≠] τ) (𝓝 a) := by
  have h := (j.middle.mul j.scales.length).add_const a
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [j.scales.gap] with t ht
  rw [div_mul_cancel₀ _ ht.ne',sub_add_cancel]

lemma simplify (ha : a=α) (hb : b=β) (hc : c=γ) : Expansion τ ρ p α β γ := by
  rwa [←ha,←hb,←hc]

lemma eq (he : p =ᶠ[𝓝[≠] τ] q) : Expansion τ ρ q a b c :=
  ⟨j.scales,j.last.congr' (he.mono fun _ ht => by rw [ht])⟩

lemma add (k : Expansion τ ρ q α β γ) :
    Expansion τ ρ (fun t => p t+q t) (a+α) (b+β) (c+γ) := by
  refine ⟨j.scales,(j.last.add k.last).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

lemma sub (k : Expansion τ ρ q α β γ) :
    Expansion τ ρ (fun t => p t-q t) (a-α) (b-β) (c-γ) := by
  refine ⟨j.scales,(j.last.sub k.last).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

lemma mul (k : Expansion τ ρ q α β γ) :
    Expansion τ ρ (fun t => p t*q t) (a*α) (a*β+b*α) (a*γ+c*α) := by
  have h := ((j.value.mul k.last).add (j.last.mul_const α)).add
    ((j.middle.mul j.scales.second).const_mul β)
  rw [mul_zero,mul_zero,add_zero] at h
  refine ⟨j.scales,h.congr' ?_⟩
  filter_upwards [j.scales.gap] with t ht
  rw [show (p t-a)/ρ t*(ρ t^2/(t-τ)) = (p t-a)*ρ t/(t-τ) by
    rw [←mul_div_assoc]; field_simp]
  ring

lemma scale (r : ℝ) : Expansion τ ρ (fun t => r*p t) (r*a) (r*b) (r*c) := by
  refine ⟨j.scales,(j.last.const_mul r).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

omit j in
lemma fixed (h : Scales τ ρ) (r : ℝ) : Expansion τ ρ (fun _ => r) r 0 0 :=
  ⟨h,by simp⟩

omit j in
lemma variable_gap (h : Scales τ ρ) : Expansion τ ρ ρ 0 1 0 :=
  ⟨h,by simp⟩

end Expansion

end Impact

end Tidal.LongRange

end ThreeBody.Space
