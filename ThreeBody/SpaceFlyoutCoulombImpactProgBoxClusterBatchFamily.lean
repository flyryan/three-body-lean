module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchSeparate

/-! # Any certified finite family at all sufficiently short contact dates -/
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

open Lift

/-- The mass triples can be fixed before choosing the common date. The
values of energy and spin need not be among the observations. -/
def Alternatives (count through : ℕ) (G : ℝ) : Prop :=
  ∃ M : Fin count → Masses, ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ z : Fin count → Event t,
    (∀ i, (z i).m=M i ∧ (z i).m.G=G ∧ (z i).energy<0 ∧ 0 < ‖(z i).angular‖^2) ∧
    (∀ i j, Jet through (z i).size t (z j).size t) ∧
    ∀ i j, i≠j → Separate (through+1) (z i) (z j)

variable {q : Layout} {p₀ : Plan q.dim} {x : q.cells ℝ} {G₀ : ℝ}

theorem Enclosed.alternatives (b : Enclosed q p₀ x) (hG : 0<G₀) :
    Alternatives (q.others+1) (q.top+1) G₀ := by
  choose m R l hg hs h using fun i => (b.ready i).produce hG
  refine ⟨m,?_⟩
  have hh := eventually_all.mpr h
  filter_upwards [hh] with t ht
  choose z hm hd using ht
  have scale (i : q.Slot) : ScaleFor (state q x i) (z i).m (R i) (l i) :=
    (hm i).symm ▸ hs i
  refine ⟨z,?_,fun i j => b.solved.all_pairs (hd i) (hd j),?_⟩
  · intro i
    have hr := b.ready i
    refine ⟨hm i,by rw [hm i,hg i],(hd i).energy.trans_lt (b.negative i),?_⟩
    rw [(hd i).norm_sq,Lift.spin,hr.size,hr.stopped]
    simpa using hr.positive
  intro i j hn
  rcases lt_or_gt_of_ne hn with h₁|h₂
  · exact b.separate h₁ (hd i) (hd j) (scale i) (scale j)
  exact (b.separate h₂ (hd j) (hd i) (scale j) (scale i)).symm

theorem Pass.alternatives (h : Pass q p₀) (hG : 0<G₀) :
    Alternatives (q.others+1) (q.top+1) G₀ := by
  obtain ⟨_,k⟩ := h.enclosed
  exact k.alternatives hG

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
