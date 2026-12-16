module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchOrder

/-! # Consequences for mass spectra, energies and exact scalar observations -/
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

namespace Batch

/-- Many different physical solutions. The energies are negative, all
angular momenta are nonzero, and the masses are distinguishable even
up to scaling and permutation. Every pair first separates at the same
next term. Any one further exact reading sufficiently near the collision
distinguishes these candidates from each other. -/
def Multiple (count through : ℕ) (G : ℝ) : Prop :=
  ∃ (t : ℝ) (u : Fin count → Event t), 0<t ∧
    (∀ i, (u i).m.G=G ∧ (u i).energy<0 ∧ 0 < ‖(u i).angular‖^2) ∧
    Function.Injective (fun i => product (u i).m) ∧
    Function.Injective (fun i => (u i).energy) ∧
    Function.Injective (fun i => ‖(u i).angular‖^2) ∧
    (∀ i j, Jet through (u i).size t (u j).size t) ∧
    (∀ i j, i≠j → ¬Jet (through+1) (u i).size t (u j).size t) ∧
    ∀ᶠ s in 𝓝[≠] t, Function.Injective (fun i => (u i).size s)

theorem Alternatives.multiple {count : ℕ} {G₀ : ℝ} (h : Alternatives count n G₀)
    (he : Even (n+1)) : Multiple count n G₀ := by
  obtain ⟨M,hM⟩ := h
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,u,hg,hs,hd⟩ := (hp.and hM).exists
  refine ⟨t,u,ht,fun i => (hg i).2,?_,?_,?_,hs,fun i j hij => (hd i j hij).split,
    finite_neighborhood hs he hd⟩
  · exact fun i j hij => Classical.byContradiction fun hne => (hd i j hne).mass hij
  · exact fun i j hij => Classical.byContradiction fun hne => (hd i j hne).energy hij
  exact fun i j hij => Classical.byContradiction fun hne => (hd i j hne).spin hij

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
