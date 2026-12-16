module

public import ThreeBody.SpaceFlyoutCoulombImpactJetSlope

/-! # Separation of six physical orders -/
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
namespace Compare
variable {A B : Imprint} {r₁ r₂ v₁ v₂ : ℝ}
lemma shift_term (n : ℕ) (a : ℝ) (hp : Tendsto p (𝓝[≠] 0) (𝓝 b)) :
    Lead n (fun u => a*u^n*p u) (a*b) := by
  apply (hp.const_mul a).congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hn : u≠0 := hu
  field_simp

lemma combine {m : ℕ} (hp : Lead n p a) (hq : Lead m q b) (h : n<m) :
    Lead n (fun u => p u+q u) a := by
  simpa only [add_zero] using hp.add (hq.lower h)

lemma peel (a : ℝ) (hp : Tendsto p (𝓝[≠] 0) (𝓝 b)) (hb : b≠0)
    (hq : Lead n q c) {m : ℕ} (h : m<n) (hn : m≤9)
    (ht : Lead 9 (fun u => a*u^m*p u+q u) 0) :
    a=0 ∧ Lead 9 q 0 := by
  have he := (combine (shift_term m a hp) hq h).unique (ht.zero hn)
  have hz := (mul_eq_zero.mp he).resolve_right hb
  exact ⟨hz,by simpa only [hz,zero_mul,zero_add] using ht⟩

/-- Different scales in a single polynomial identity, sorted from
lowest to highest. The factor on the leading term stays nonzero. -/
lemma cascade (h : Tendsto p (𝓝[≠] 0) (𝓝 a)) (ha : a≠0)
    (k : Tendsto q (𝓝[≠] 0) (𝓝 b)) (hb : b≠0)
    (he : Lead 9 F c)
    (hi : Lead 9 (fun u : ℝ =>
      α*u^2*p u + (β*u^4*q u^2 + (γ*u^5*p u +
        (δ*u^6*q u + (ε*u^8*(1:ℝ)+F u))))) 0) :
    α=0 ∧ β=0 ∧ γ=0 ∧ δ=0 ∧ ε=0 ∧ c=0 := by
  have h₈ := combine (shift_term 8 ε (tendsto_const_nhds (x:=(1:ℝ)))) he (by decide)
  have h₆ := combine (shift_term 6 δ k) h₈ (by decide)
  have h₅ := combine (shift_term 5 γ h) h₆ (by decide)
  have h₄ := combine (shift_term 4 β (k.pow 2)) h₅ (by decide)
  obtain ⟨hα,z₄⟩ := peel α h ha h₄ (by decide : 2<4) (by decide) hi
  obtain ⟨hβ,z₅⟩ := peel β (k.pow 2) (pow_ne_zero _ hb) h₅ (by decide : 4<5) (by decide) z₄
  obtain ⟨hγ,z₆⟩ := peel γ h ha h₆ (by decide : 5<6) (by decide) z₅
  obtain ⟨hδ,z₈⟩ := peel δ k hb h₈ (by decide : 6<8) (by decide) z₆
  obtain ⟨hε,z₉⟩ := peel ε tendsto_const_nhds one_ne_zero he (by decide : 8<9) (by decide) z₈
  exact ⟨hα,hβ,hγ,hδ,hε,he.unique z₉⟩

end Compare

end Impact

end Tidal.LongRange

end ThreeBody.Space
