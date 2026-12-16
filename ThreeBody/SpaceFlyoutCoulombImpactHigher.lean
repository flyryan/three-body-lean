module

public import ThreeBody.SpaceFlyoutCoulombImpactHighClock

/-! # Ordered scales of the scalar record through the squared gap -/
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
/-- p(t) = a + b ρ(t) + c (t-τ) + r ρ(t)^2 + o(ρ(t)^2). -/
structure Higher (τ : ℝ) (ρ p : ℝ → ℝ) (a b c r : ℝ) : Prop where
  scales : Scales τ ρ
  top : Tendsto (fun t => (p t-a-b*ρ t-c*(t-τ))/ρ t^2) (𝓝[≠] τ) (𝓝 r)

namespace Higher
variable (j : Higher τ ρ p a b c r)
include j

lemma expansion : Expansion τ ρ p a b c := by
  have h := (j.top.mul j.scales.second).add_const c
  rw [mul_zero,zero_add] at h
  refine ⟨j.scales,h.congr' ?_⟩
  filter_upwards [j.scales.gap,eventually_mem_nhdsWithin] with t ht hu
  have hn := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma simplify (ha : a=α) (hb : b=β) (hc : c=γ) (hr : r=δ) : Higher τ ρ p α β γ δ := by
  rwa [←ha,←hb,←hc,←hr]

lemma eq (he : p =ᶠ[𝓝[≠] τ] q) : Higher τ ρ q a b c r :=
  ⟨j.scales,j.top.congr' (he.mono fun _ ht => by rw [ht])⟩

lemma add (k : Higher τ ρ q α β γ δ) :
    Higher τ ρ (fun t => p t+q t) (a+α) (b+β) (c+γ) (r+δ) := by
  refine ⟨j.scales,(j.top.add k.top).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

lemma sub (k : Higher τ ρ q α β γ δ) :
    Higher τ ρ (fun t => p t-q t) (a-α) (b-β) (c-γ) (r-δ) := by
  refine ⟨j.scales,(j.top.sub k.top).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

lemma mul (k : Higher τ ρ q α β γ δ) :
    Higher τ ρ (fun t => p t*q t) (a*α) (a*β+b*α) (a*γ+c*α) (a*δ+r*α+b*β) := by
  have h := ((k.top.const_mul a).add (j.top.mul_const α)).add
    (j.expansion.middle.mul k.expansion.middle)
  refine ⟨j.scales,h.congr' ?_⟩
  exact Eventually.of_forall fun t => by ring

lemma scale (v : ℝ) : Higher τ ρ (fun t => v*p t) (v*a) (v*b) (v*c) (v*r) := by
  refine ⟨j.scales,(j.top.const_mul v).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

omit j in
lemma fixed (h : Scales τ ρ) (r : ℝ) : Higher τ ρ (fun _ => r) r 0 0 0 :=
  ⟨h,by simp⟩

omit j in
lemma variable_gap (h : Scales τ ρ) : Higher τ ρ ρ 0 1 0 0 :=
  ⟨h,by simp⟩

end Higher

end Impact

end Tidal.LongRange

end ThreeBody.Space
