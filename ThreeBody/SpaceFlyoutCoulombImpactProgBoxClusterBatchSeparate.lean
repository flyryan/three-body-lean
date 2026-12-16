module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchMass

/-! # Pairwise separation of all masses and measurements -/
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
variable {q : Layout} {p₀ : Plan q.dim} {x : q.cells ℝ}
  {i j : q.Slot} {R₀ R₁ ℓ₀ : ℝ} {u v : Event t}

structure Separate (m : ℕ) (u v : Event t) : Prop where
  mass : product u.m ≠ product v.m
  energy : u.energy ≠ v.energy
  spin : ‖u.angular‖^2 ≠ ‖v.angular‖^2
  term : u.row m ≠ v.row m

lemma Separate.symm {m : ℕ} (s : Separate m u v) : Separate m v u :=
  ⟨s.mass.symm,s.energy.symm,s.spin.symm,s.term.symm⟩

lemma Separate.split {m : ℕ} (s : Separate m u v) : ¬ Jet m u.size t v.size t := by
  intro h
  exact s.term ((term_jet _ _ _ _ _).mp h m le_rfl)

namespace Enclosed

theorem separate (b : Enclosed q p₀ x) (hij : i < j) (fa : Describes (state q x i) u)
    (fb : Describes (state q x j) v) (sa : ScaleFor (state q x i) u.m R₀ ℓ)
    (sb : ScaleFor (state q x j) v.m R₁ ℓ₀) : Separate (q.top+2) u v := by
  obtain ⟨he,hv,hm,hs⟩ := b.accepted.differences i j hij
  have ha := b.reads i
  have hb := b.reads j
  constructor
  · apply product_ne sa sb
    have ha' : Holds bits (share q p₀.region i) (share q x i) := b.interval _
    have hb' : Holds bits (share q p₀.region j) (share q x j) := b.interval _
    exact away_sound (contrast_read sim_ball ha hb ha' hb') hm
  · rw [fa.energy,fb.energy,←energy_eq,←energy_eq]
    exact sub_ne_zero.mp (away_sound
      (sim_ball.minus (energy_read sim_ball ha) (energy_read sim_ball hb)) he)
  · rw [fa.norm_sq,fb.norm_sq]
    have h := sub_ne_zero.mp (away_sound (sim_ball.minus ha.V hb.V) hv)
    simpa [Lift.spin,state,datum,input] using h
  rw [←sub_ne_zero,←fa.delta fb]
  exact away_sound (gap_read sim_ball ha hb le_rfl) hs

end Enclosed

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
