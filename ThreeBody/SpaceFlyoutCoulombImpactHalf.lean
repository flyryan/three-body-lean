module

public import ThreeBody.SpaceFlyoutCoulombImpactTimeWeight

/-! # A fractional jet retaining the next time-odd coefficient -/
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

/-- p = a + bρ + cρ² + rρ³ + vρ²(t−τ) + o(ρ²(t−τ)). -/
structure Half (τ : ℝ) (ρ p : ℝ → ℝ) (a b c r v : ℝ) : Prop where
  scales : Scales τ ρ
  top : Tendsto (fun t => (p t-a-b*ρ t-c*ρ t^2-r*ρ t^3)/(ρ t^2*(t-τ)))
    (𝓝[≠] τ) (𝓝 v)

namespace Half
variable (j : Half τ ρ p a b c r v)
include j

lemma cube : Jet3 τ ρ p a b c r := by
  have h := (j.top.mul j.scales.first).add_const r
  rw [mul_zero,zero_add] at h
  refine ⟨j.scales,h.congr' ?_⟩
  filter_upwards [j.scales.gap,self_mem_nhdsWithin] with t ht hu
  have he := sub_ne_zero.mpr (show t≠τ from hu)
  field_simp
  ring

lemma simplify (ha : a=α) (hb : b=β) (hc : c=γ) (hr : r=δ) (hv : v=ξ) :
    Half τ ρ p α β γ δ ξ := by
  rwa [←ha,←hb,←hc,←hr,←hv]

lemma eq (he : p =ᶠ[𝓝[≠] τ] q) : Half τ ρ q a b c r v :=
  ⟨j.scales,j.top.congr' (he.mono fun _ ht => by rw [ht])⟩

lemma add (k : Half τ ρ q α β γ δ ξ) :
    Half τ ρ (fun t => p t+q t) (a+α) (b+β) (c+γ) (r+δ) (v+ξ) := by
  refine ⟨j.scales,(j.top.add k.top).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

lemma sub (k : Half τ ρ q α β γ δ ξ) :
    Half τ ρ (fun t => p t-q t) (a-α) (b-β) (c-γ) (r-δ) (v-ξ) := by
  refine ⟨j.scales,(j.top.sub k.top).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

lemma scale (w : ℝ) : Half τ ρ (fun t => w*p t) (w*a) (w*b) (w*c) (w*r) (w*v) := by
  refine ⟨j.scales,(j.top.const_mul w).congr' <| Eventually.of_forall fun t => ?_⟩
  ring

omit j in
lemma fixed (h : Scales τ ρ) (r : ℝ) : Half τ ρ (fun _ => r) r 0 0 0 0 :=
  ⟨h,by simp⟩

omit j in
lemma gap (h : Scales τ ρ) : Half τ ρ ρ 0 1 0 0 0 :=
  ⟨h,by simp⟩

end Half

end Impact

end Tidal.LongRange

end ThreeBody.Space
