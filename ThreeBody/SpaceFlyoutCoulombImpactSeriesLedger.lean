module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesRows

/-! # The normalized dynamics and coefficient table agree -/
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
open Flyout (left right)
open Multipole
namespace ContactSeries
/-- Relates a scalar coefficient table to the normalized Jacobi equations. -/
structure Ledger (m : Constants) (v₀ : Rows) (X Y : ℝ → E) (k₁ l₁ r₁ s₁ : ℝ → ℝ) : Prop where
  ax : AnalyticAt ℝ X 0
  ay : AnalyticAt ℝ Y 0
  inn : ∀ᶠ u in 𝓝[≠] (0:ℝ), euler (euler X) u =
    -euler X u+k₁ u • X u+l₁ u • Y u
  out : ∀ᶠ u in 𝓝[≠] (0:ℝ), euler (euler Y) u =
    (3:ℝ) • euler Y u+r₁ u • X u+s₁ u • Y u
  central : Reciprocal v₀.a v₀.p
  first : Reciprocal (v₀.side (m.c*m.k)) v₀.q
  second : Reciprocal (v₀.side (-m.b*m.k)) v₀.s
  k : Expands k₁ (v₀.coreF m)
  l : Expands l₁ (v₀.tiltF m)
  r : Expands r₁ (v₀.recoilF m)
  t : Expands s₁ (v₀.outerF m)
  a : Expands (fun u => ⟪X u,X u⟫) v₀.a
  b : Expands (fun u => ⟪X u,Y u⟫) v₀.b
  c : Expands (fun u => ⟪Y u,Y u⟫) v₀.c
  d : Expands (fun u => ⟪X u,euler X u⟫) v₀.d
  e : Expands (fun u => ⟪euler X u,Y u⟫) v₀.e
  f : Expands (fun u => ⟪X u,euler Y u⟫) v₀.f
  g : Expands (fun u => ⟪Y u,euler Y u⟫) v₀.g
  h : Expands (fun u => ⟪euler X u,euler X u⟫) v₀.h
  i : Expands (fun u => ⟪euler X u,euler Y u⟫) v₀.i
  j : Expands (fun u => ⟪euler Y u,euler Y u⟫) v₀.j

namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

lemma ledger :
    ∃ k₁ l₁ r₁ s₁, Ledger (constants M ℓ R) (rows (constants M ℓ R) X Y) X Y k₁ l₁ r₁ s₁ := by
  let m := constants M ℓ R
  have hb : AnalyticAt ℝ (nearB m X Y) 0 := side_reg l.ax l.ay _
  have hc : AnalyticAt ℝ (nearC m X Y) 0 := side_reg l.ax l.ay _
  have hx : ‖X 0‖=1 := l.x₀.symm ▸ l.unit
  have h₁ := expand (cube_norm_reg l.ax hx)
  have h₂ := expand (cube_norm_reg hb l.side_units.1)
  have h₃ := expand (cube_norm_reg hc l.side_units.2)
  have h₄ := euler_analytic l.ax
  have h₅ := euler_analytic l.ay
  refine ⟨_,_,_,_,l.ax,l.ay,l.dynamics.close,l.dynamics.far,
    reciprocal l.ax hx (expand_dot l.ax l.ax),
    reciprocal hb l.side_units.1 (side_dot l.ax l.ay m _),
    reciprocal hc l.side_units.2 (side_dot l.ax l.ay m _),?_,?_,?_,?_,
    expand_dot l.ax l.ax,expand_dot l.ax l.ay,expand_dot l.ay l.ay,
    expand_dot l.ax h₄,expand_dot h₄ l.ay,expand_dot l.ax h₅,
    expand_dot l.ay h₅,expand_dot h₄ h₄,expand_dot h₄ h₅,expand_dot h₅ h₅⟩
  · exact ((expand_const 2).sub (h₁.scale 2)).add
      ((((h₃.scale m.b).add (h₂.scale m.c)).scale (-9*m.h*m.k)).shift 6)
  · exact ((h₃.sub h₂).scale (9*m.h)).shift 4
  · exact ((h₃.sub h₂).scale (9*m.g*m.b*m.c*m.k)).shift 8
  · exact (((h₂.scale m.b).add (h₃.scale m.c)).scale (-9*m.g)).shift 6

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
