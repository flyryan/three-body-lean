module

public import ThreeBody.SpaceFlyoutCoulombImpactHalfProduct
public import ThreeBody.SpaceFlyoutCoulombImpactSixth

/-! # A signed tidal-rate observation from a single scalar trace -/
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

/-- The first rate of the tide is read on a signed scale.
The factors t−τ and S−γ(t−τ)−β use ordinary physical time only. -/
def seventh (τ η β δ γ σ ξ : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  (sixth τ η β δ γ σ p t - ξ)/((t-τ)*(p t-γ*(t-τ)-β))

structure Seventh (τ η β δ γ σ ξ v : ℝ) (p : ℝ → ℝ) : Prop
    extends Sixth τ η β δ γ σ ξ p where
  slope : Tendsto (seventh τ η β δ γ σ ξ p) (𝓝[≠] τ) (𝓝 v)

lemma Seventh.unique (j : Seventh τ η β δ γ σ ξ v p) (k : Seventh τ μ α ι ω ε ζ r p) :
    η=μ ∧ β=α ∧ δ=ι ∧ γ=ω ∧ σ=ε ∧ ξ=ζ ∧ v=r := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := j.toSixth.unique k.toSixth
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,tendsto_nhds_unique j.slope k.slope⟩

lemma Seventh.convert (j : Seventh τ η β δ γ σ ξ v p) (he : p =ᶠ[𝓝[≠] τ] q) :
    Seventh τ η β δ γ σ ξ v q :=
  ⟨j.toSixth.convert he,j.slope.congr' (he.mono fun _ ht => by simp only [seventh,sixth,ht])⟩

lemma Half.observe (j : Half τ ρ F 0 0 0 a v) (hm : 0 < μ)
    (hp : Tendsto (fun t => ρ t*p t) (𝓝[≠] τ) (𝓝 μ))
    (he : ∀ᶠ t in 𝓝[≠] τ, F t/ρ t^3*μ^4=q t) :
    Tendsto (fun t => (q t-a*μ^4)/((t-τ)*p t)) (𝓝[≠] τ) (𝓝 (v*μ^3)) := by
  have hh := (j.top.mul_const (μ^4)).div hp hm.ne'
  rw [show v*μ^4/μ=v*μ^3 by field_simp] at hh
  apply hh.congr'
  filter_upwards [j.scales.gap,he,self_mem_nhdsWithin] with t ht hu hw
  rw [←hu,Pi.div_apply]
  simp only [sub_zero,zero_mul,div_eq_mul_inv,mul_inv]
  have hn := ht.ne'
  field_simp

end Impact

end Tidal.LongRange

end ThreeBody.Space
