module

public import ThreeBody.SpaceFlyoutCoulombImpactClockJet

/-! # Eliminating the unknown pair separation from the two clock corrections -/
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
/-- The finite, centered scalar after cancelling the leading cubic pole. -/
def centered (τ η β : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  ((t-τ)^2*(p t-β)^3/η-1)*(p t-β)^2

/-- An observable pair of higher coefficients. No binary coordinate occurs. -/
structure Detail (τ η β δ γ : ℝ) (p : ℝ → ℝ) : Prop extends Features τ η β p where
  even : Tendsto (centered τ η β p) (𝓝[≠] τ) (𝓝 δ)
  odd : Tendsto (fun t => (centered τ η β p t-δ)/(3*(t-τ)*(p t-β))) (𝓝[≠] τ) (𝓝 γ)

lemma Detail.unique (j : Detail τ η β δ γ p) (k : Detail τ μ α ι ω p) :
    η=μ ∧ β=α ∧ δ=ι ∧ γ=ω := by
  obtain ⟨rfl,rfl⟩ := j.toFeatures.unique k.toFeatures
  obtain rfl := tendsto_nhds_unique j.even k.even
  exact ⟨rfl,rfl,rfl,tendsto_nhds_unique j.odd k.odd⟩

lemma Detail.convert (j : Detail τ η β δ γ p) (he : p =ᶠ[𝓝[≠] τ] q) :
    Detail τ η β δ γ q :=
  ⟨j.toFeatures.convert he,j.even.congr' (he.mono fun _ ht => by simp only [centered,ht]),
    j.odd.congr' (he.mono fun _ ht => by simp only [centered,ht])⟩

lemma cubic_multiplication (j : Expansion τ ρ p (-3*h) (72/7*h^2) 0)
    (k : Expansion τ ρ q h 0 γ) :
    Expansion τ ρ (fun t => (((1+ρ t*p t)*(1+ρ t*q t)^3-1)/ρ t)*(1+ρ t*q t)^2)
      0 (30/7*h^2) (3*γ) := by
  have h₁ := Expansion.fixed j.scales 1
  have g := h₁.add ((Expansion.variable_gap j.scales).mul k)
  have gs := g.mul g
  have hh := ((j.mul (gs.mul g)).add (k.mul ((gs.add g).add h₁))).mul gs
  apply (hh.simplify (α:=0) (β:=30/7*h^2) (γ:=3*γ) (by ring) (by ring) (by ring)).eq
  filter_upwards [j.scales.gap] with t ht
  field_simp
  ring

lemma centered_algebra (hr : 0 < r) (hμ : 0 < μ) (hβ : β=a-μ*h)
    (ho : b=μ/r+c) :
    (((1+r*((u^2/r^3/(2/(9*κ))-1)/r))*(1+r*(h+(c-a)/μ))^3-1)/r)*
      (1+r*(h+(c-a)/μ))^2 =
    ((((u^2*(b-β)^3/firstCoeff κ μ)-1)*(b-β)^2)*r/μ^2) := by
  rw [show 1+r*(h+(c-a)/μ) = (b-β)*r/μ by rw [ho,hβ]; field_simp; ring,
    mul_div_cancel₀ _ hr.ne',add_sub_cancel,firstCoeff]
  field_simp

end Impact

end Tidal.LongRange

end ThreeBody.Space
