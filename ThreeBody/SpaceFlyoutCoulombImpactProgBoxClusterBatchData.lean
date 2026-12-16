module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchExtract
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterEvent

/-! # Comparing actual measurements in every regularized motion -/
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

variable {q : Layout} {x : q.cells ℝ}

noncomputable def state (q : Layout) (x : q.cells ℝ) (i : q.Slot) :=
  datum (full q x i * share q x i) (x 1 * share q x i) (skew q x i)
    (angle q x i) (velocity q x i) (inner q x i) (full q x i) (x 1)

lemma as_input (i : q.Slot) : systemInput q x i=input (state q x i) :=
  to_input _ _ _ _ _ _ _ _

lemma balance_ok (i : q.Slot) : balance (input (state q x i))=0 := by
  change full q x i * (x 1 * share q x i)-x 1*(full q x i * share q x i)=0
  ring

lemma shape_ok (h : Root q x) (i : q.Slot) : shape (input (state q x i))=0 := by
  rw [←as_input]
  exact h.shape_zero i

lemma sixth (i : q.Slot) : (state q x i).c6=x 2-full q x 0+x 1*x 0 := by
  simp only [Data.c6,state,datum,velocity,Engine.add,Engine.mul,Engine.sub]
  ring

lemma eighth (i : q.Slot) : (state q x i).c8=x 1*(x 0)^2/28 := by
  simp only [Data.c8,state,datum,inner]
  split
  · norm_num [Engine.sub,num]
  rfl

lemma low (i j : q.Slot) (n : ℕ) (hn : n<10) :
    (state q x i).coefficient n=(state q x j).coefficient n := by
  interval_cases n <;> try rfl
  · exact (sixth i).trans (sixth j).symm
  · exact (eighth i).trans (eighth j).symm
  simp [Data.coefficient,Data.c9,state,datum]

variable {u v : Event t} {i j : q.Slot}

theorem Root.all_pairs (r₀ : Root q x)
    (a : Describes (state q x i) u) (b : Describes (state q x j) v) :
    Jet (q.top+1) u.size t v.size t := by
  refine a.matches b (low i j) ?_ q.top_even
  intro n hn hm he
  have hi := r₀.gap_zero i n hn hm he
  have hj := r₀.gap_zero j n hn hm he
  rw [←as_input,←as_input]
  exact sub_eq_zero.mpr ((sub_eq_zero.mp hi).symm.trans (sub_eq_zero.mp hj))

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
