module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioRecord

/-! # Realization and two-sided strict order for every sufficiently short date -/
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

variable {keep : Bool} {x : Point 15} {G₀ : ℝ} {u v w : Event t}

theorem Root.provide (j : Root keep x) (hG : 0<G₀) :
    ∃ M N L : Masses, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u v w : Event t,
      u.m=M ∧ v.m=N ∧ w.m=L ∧ Record keep G₀ u v w := by
  obtain ⟨M,_,_,e₁,ha,fa⟩ := j.ready_a.produce hG
  obtain ⟨N,_,_,e₂,hb,fb⟩ := j.ready_b.produce hG
  obtain ⟨L,_,_,e₃,hc,fc⟩ := j.ready_c.produce hG
  refine ⟨M,N,L,?_⟩
  filter_upwards [fa,fb,fc] with t ht₂ ht₃ ht₄
  obtain ⟨u,rfl,hu⟩ := ht₂
  obtain ⟨v,rfl,hv⟩ := ht₃
  obtain ⟨w,rfl,hw⟩ := ht₄
  exact ⟨u,v,w,rfl,rfl,rfl,j.record hu hv hw ⟨e₁,e₂,e₃⟩
    ⟨j.large_c hc,(j.large_a ha).1,(j.large_a ha).2,j.large_b hb⟩⟩

namespace Record
variable (r₀ : Record keep G₀ u v w)
include r₀

theorem order : v.row 18 < u.row 18 ∧ u.row 18 < w.row 18 := by
  have hs := r₀.gapAB
  have ht := r₀.gapAC
  cases keep <;> norm_num [reached] at hs ht <;> constructor <;> linarith only [hs,ht]

lemma cross : Jet 17 v.size t w.size t := Event.chain r₀.first r₀.second

theorem separated :
    ¬Jet 18 v.size t u.size t ∧ ¬Jet 18 u.size t w.size t ∧ ¬Jet 18 v.size t w.size t :=
  ⟨Event.split r₀.order.1,Event.split r₀.order.2,Event.split (r₀.order.1.trans r₀.order.2)⟩

theorem strictly_ordered :
    ∀ᶠ s in 𝓝[≠] t, v.size s < u.size s ∧ u.size s < w.size s := by
  have h : Jet 17 v.size t u.size t := by
    rw [term_jet]
    exact fun i hi => ((term_jet _ _ _ _ _).mp r₀.first i hi).symm
  exact (Event.eventually_lt h r₀.order.1).and (Event.eventually_lt r₀.second r₀.order.2)

end Record

end Trio

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
