module

public import ThreeBody.SpaceFlyoutCoulombImpactHighNormalized

/-! # A fifth coefficient of the directly observable scalar at a binary -/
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
/-- The third finite remainder after centering. -/
def fifth (τ η β δ γ : ℝ) (p : ℝ → ℝ) (t : ℝ) :=
  (centered τ η β p t-δ-3*γ*(t-τ)*(p t-β))*(p t-β)

/-- These limits use only readings at physical times distinct from the impact. -/
structure Refined (τ η β δ γ σ : ℝ) (p : ℝ → ℝ) : Prop extends Detail τ η β δ γ p where
  high : Tendsto (fifth τ η β δ γ p) (𝓝[≠] τ) (𝓝 σ)

lemma Refined.unique (j : Refined τ η β δ γ σ p) (k : Refined τ μ α ι ω ε p) :
    η=μ ∧ β=α ∧ δ=ι ∧ γ=ω ∧ σ=ε := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := j.toDetail.unique k.toDetail
  exact ⟨rfl,rfl,rfl,rfl,tendsto_nhds_unique j.high k.high⟩

lemma Refined.convert (j : Refined τ η β δ γ σ p) (he : p =ᶠ[𝓝[≠] τ] q) :
    Refined τ η β δ γ σ q :=
  ⟨j.toDetail.convert he,j.high.congr' (he.mono fun _ ht => by simp only [fifth,centered,ht])⟩

lemma high_product (j : Higher τ ρ p (-3*h) (72/7*h^2) 0 (-800/21*h^3-δ/(6*κ)))
    (k : Higher τ ρ q h 0 γ (δ/(2*κ))) :
    Higher τ ρ (fun t => (((1+ρ t*p t)*(1+ρ t*q t)^3-1)/ρ t)*(1+ρ t*q t)^2)
      0 (30/7*h^2) (3*γ) (4*δ/(3*κ)-20/3*h^3) := by
  have h₁ := Higher.fixed j.scales 1
  have g := h₁.add ((Higher.variable_gap j.scales).mul k)
  have gs := g.mul g
  have hh := ((j.mul (gs.mul g)).add (k.mul ((gs.add g).add h₁))).mul gs
  apply (hh.simplify (α:=0) (β:=30/7*h^2) (γ:=3*γ) (δ:=4*δ/(3*κ)-20/3*h^3)
    (by ring) (by ring) (by ring) (by ring)).eq
  filter_upwards [j.scales.gap] with t ht
  field_simp
  ring

lemma read_refined (hm : 0 < μ) (h₀ : Features τ η β p)
    (he : Higher τ ρ (fun t => centered τ η β p t * ρ t / μ^2) 0 b (3*(γ/μ)) δ)
    (hq : Tendsto q (𝓝[≠] τ) (𝓝 a))
    (hp : p =ᶠ[𝓝[≠] τ] fun t => μ/ρ t+q t) :
    Refined τ η β (b*μ^2) γ (δ*μ^3) p := by
  have hj : Tendsto (fun t => ρ t*(p t-β)) (𝓝[≠] τ) (𝓝 μ) := by
    have hz := (he.scales.length.mul (hq.sub_const β)).const_add μ
    rw [zero_mul,add_zero] at hz
    apply hz.congr'
    filter_upwards [he.scales.gap,hp] with t ht hu
    rw [hu]
    field_simp
    ring
  refine ⟨read_detail hm h₀ he.expansion hj,?_⟩
  have hl := ((he.top.mul_const (μ^2)).sub
    ((he.scales.first.const_mul (3*γ)).mul (hq.sub_const β))).mul hj
  rw [show (δ*μ^2-3*γ*0*(a-β))*μ=δ*μ^3 by ring] at hl
  apply hl.congr'
  filter_upwards [he.scales.gap,hp] with t hr hv
  dsimp only [fifth]
  rw [hv,sub_zero]
  field_simp
  ring

end Impact

end Tidal.LongRange

end ThreeBody.Space
