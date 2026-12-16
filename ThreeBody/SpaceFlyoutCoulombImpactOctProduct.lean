module

public import ThreeBody.SpaceFlyoutCoulombImpactOctNormalized

/-! # Separating the fourth coefficient from the three lower-order terms -/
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

def excessCoeff (κ μ h γ χ ξ : ℝ) :=
  ξ/(3*μ*κ)+36/11*h*(γ/κ)+30/11*(χ/κ)+15705/539*h^4

lemma jet_product (j : Jet3 τ ρ p (-3*h) (72/7*h^2) (-800/21*h^3-γ/(6*κ))
    (80000/539*h^4+14/11*h*(γ/κ)-3/11*(χ/κ)))
    (k : Jet3 τ ρ q h 0 (γ/(2*κ)) (χ/κ+ξ/(9*μ*κ))) :
    Jet3 τ ρ (fun t => (((1+ρ t*p t)*(1+ρ t*q t)^3-1)/ρ t)*(1+ρ t*q t)^2)
      0 (30/7*h^2) (4*γ/(3*κ)-20/3*h^3)
      (ξ/(3*μ*κ)+64/33*h*(γ/κ)+30/11*(χ/κ)+57895/1617*h^4) := by
  have h₁ := Jet3.fixed j.scales 1
  have g := h₁.add ((Jet3.variable_gap j.scales).mul k)
  have gs := g.mul g
  have hh := ((j.mul (gs.mul g)).add (k.mul ((gs.add g).add h₁))).mul gs
  apply (hh.simplify (α:=0) (β:=30/7*h^2) (γ:=4*γ/(3*κ)-20/3*h^3)
    (δ:=ξ/(3*μ*κ)+64/33*h*(γ/κ)+30/11*(χ/κ)+57895/1617*h^4)
    (by ring) (by ring) (by ring) (by ring)).eq
  filter_upwards [j.scales.gap] with t ht
  field_simp
  ring

lemma jet_finish (j : Jet3 τ ρ p 0 a b c) (k : Jet3 τ ρ q h 0 θ v) :
    Tendsto (fun t => ((p t-a*ρ t)*(1+ρ t*q t)-b*ρ t^2)*(1+ρ t*q t)/ρ t^3)
      (𝓝[≠] τ) (𝓝 (c+b*h)) := by
  have g := Jet3.variable_gap j.scales
  have z := (Jet3.fixed j.scales 1).add (g.mul k)
  have hw := (((j.sub (g.scale a)).mul z).sub ((g.mul g).scale b)).mul z
  have hx := hw.simplify (α:=0) (β:=0) (γ:=0) (δ:=c+b*h)
    (by ring) (by ring) (by ring) (by ring)
  simpa only [zero_mul,sub_zero,←sq] using hx.top

end Impact

end Tidal.LongRange

end ThreeBody.Space
