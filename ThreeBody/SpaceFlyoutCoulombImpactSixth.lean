module

public import ThreeBody.SpaceFlyoutCoulombImpactOctProduct

/-! # A sixth reading in physical time after subtracting the drift -/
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

/-- Use the first five coefficients at the same site. No labels, masses,
external motion or choice of auxiliary time appear in the reading. -/
def sixth (τ η β δ γ σ : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  let y := p t - γ*(t-τ) - β
  ((((t-τ)^2*y^3/η-1)*y^2-δ)*y-σ)*y

structure Sixth (τ η β δ γ σ ξ : ℝ) (p : ℝ → ℝ) : Prop
    extends Refined τ η β δ γ σ p where
  last : Tendsto (sixth τ η β δ γ σ p) (𝓝[≠] τ) (𝓝 ξ)

lemma Sixth.unique (j : Sixth τ η β δ γ σ ξ p) (k : Sixth τ μ α ι ω ε ζ p) :
    η=μ ∧ β=α ∧ δ=ι ∧ γ=ω ∧ σ=ε ∧ ξ=ζ := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := j.toRefined.unique k.toRefined
  exact ⟨rfl,rfl,rfl,rfl,rfl,tendsto_nhds_unique j.last k.last⟩

lemma Sixth.convert (j : Sixth τ η β δ γ σ ξ p) (he : p =ᶠ[𝓝[≠] τ] q) :
    Sixth τ η β δ γ σ ξ q :=
  ⟨j.toRefined.convert he,j.last.congr' (he.mono fun _ ht => by simp only [sixth,ht])⟩

lemma sixth_algebra (hr : 0 < r) (hμ : 0 < μ) (hβ : β=a-μ*h) (ho : b=μ/r+c) :
    let p := ((u^2/r^3/(2/(9*κ))-1)/r)
    let z := 1+r*(h+(c-a)/μ)
    ((((((1+r*p)*z^3-1)/r)*z^2-δ*r)*z-σ*r^2)*z/r^3)*μ^4 =
      (((u^2*(b-β)^3/firstCoeff κ μ-1)*(b-β)^2-δ*μ^2)*(b-β)-σ*μ^3)*(b-β) := by
  dsimp only
  rw [centered_algebra hr hμ hβ ho,
    show 1+r*(h+(c-a)/μ) = (b-β)*r/μ by rw [ho,hβ];field_simp;ring]
  field_simp

end Impact

end Tidal.LongRange

end ThreeBody.Space
