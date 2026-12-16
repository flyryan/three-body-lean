module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioFamily
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioSameEnergy
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioSameSpin

/-! # Three physical records when one total is known -/
@[expose] public section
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
namespace Program
namespace ProofBox
open Enclosures
open Engine (num)
local infixl:65 " +ₚ " => Engine.add
local infixl:65 " -ₚ " => Engine.sub
local infixl:70 " *ₚ " => Engine.mul
local infixl:70 " /ₚ " => Engine.byNat
namespace Cluster

namespace Trio

/-- With either the total energy or the full angular momentum supplied
there can be at least three compatible explanations through order 17.
The same three mass triples work for every sufficiently short positive
time, with the launch data adjusted to place the collision. -/
theorem seventeen (keep : Bool) (G : ℝ) (hG : 0<G) :
    ∃ M N L : Masses, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u v w : Event t,
      u.m=M ∧ v.m=N ∧ w.m=L ∧ Record keep G u v w := by
  have h : ∃ x, Root keep x := by
    cases keep
    · exact SameSpin.exists_root
    exact SameEnergy.exists_root
  obtain ⟨_,j⟩ := h
  exact j.provide hG

/-- A statement in terms of measured quantities. Each Event includes
a maximal, globally defined regularized flight from an ordinary start,
first contact of bodies two and three at t, inertia one and slope zero. -/
theorem three_records (keep : Bool) (G : ℝ) (hG : 0<G) :
    ∃ (t : ℝ) (u v w : Event t),
      0<t ∧ u.m.G=G ∧ v.m.G=G ∧ w.m.G=G ∧
      largest w.m < 59/100 ∧ 59/100 < largest u.m ∧
      largest u.m < 62/100 ∧ 7/10 < largest v.m ∧
      u.energy<0 ∧ v.energy<0 ∧ w.energy<0 ∧
      u.energy=v.energy ∧ u.angular=v.angular ∧ 0 < ‖u.angular‖^2 ∧
      (if keep then u.energy=w.energy ∧ ‖u.angular‖^2 < ‖w.angular‖^2
        else u.angular=w.angular ∧ u.energy<w.energy) ∧
      Jet 17 u.size t v.size t ∧ Jet 17 u.size t w.size t ∧ Jet 17 v.size t w.size t ∧
      ¬Jet 18 v.size t u.size t ∧ ¬Jet 18 u.size t w.size t ∧ ¬Jet 18 v.size t w.size t ∧
      ∀ᶠ s in 𝓝[≠] t, v.size s < u.size s ∧ u.size s < w.size s := by
  obtain ⟨_,_,_,hh⟩ := seventeen keep G hG
  obtain ⟨t,u,v,w,_,_,_,h⟩ := hh.exists
  obtain ⟨h₁,h₂,h₃⟩ := h.gravity
  obtain ⟨m₁,m₂,m₃,m₄⟩ := h.masses
  obtain ⟨e₁,e₂,e₃⟩ := h.bound
  obtain ⟨d₁,d₂,d₃⟩ := h.pair
  obtain ⟨s₁,s₂,s₃⟩ := h.separated
  exact ⟨t,u,v,w,u.hit.positive,h₁,h₂,h₃,m₁,m₂,m₃,m₄,e₁,e₂,e₃,d₁,d₂,d₃,
    h.conserved,h.first,h.second,h.cross,s₁,s₂,s₃,h.strictly_ordered⟩

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
