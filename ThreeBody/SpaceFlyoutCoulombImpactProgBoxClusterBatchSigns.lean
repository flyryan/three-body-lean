module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchData

/-! # Realizing every branch at negative energy -/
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

variable {q : Layout} {x : q.cells ℝ} {j : Plan q.dim}

lemma away_sound {u : Ball} {z : ℝ} (h : Holds bits u z) (ha : away u) : z ≠ 0 := by
  rintro rfl
  have hm : (u.rad:ℝ) < |(u.mid:ℝ)| := by
    exact_mod_cast show u.rad < |u.mid| from ha
  simp [Holds,Enclosures.read,abs_mul,abs_of_pos (gap_pos bits)] at h
  linarith only [h,mul_lt_mul_of_pos_right hm (gap_pos bits)]

section
variable {S T₀ : Type} [Engine S] [Engine T₀] {R : S → T₀ → Prop} (sim : Sim R)
  {u v : Input S} {u' v' : Input T₀} (hu : Reads R u u') (hv : Reads R v v')

include sim hu

theorem energy_read : R (totalE u) (totalE u') :=
  sim.minus (sim.plus (sim.by_nat 9 (sim.times (sim.times (sim.nat 5) hu.Λ) hu.a))
    (sim.by_nat 2 hu.V)) hu.g

theorem weight_read {s : S} {s' : T₀} (hs : R s s') :
    R (weight u s) (weight u' s') :=
  sim.times (sim.times (sim.times hs (sim.minus (sim.nat 1) hs))
    (sim.minus (sim.nat 1) hs)) hu.r

include hv in
theorem contrast_read {s t : S} {s' t' : T₀} (hs : R s s') (ht : R t t') :
    R (contrast u v s t) (contrast u' v' s' t') :=
  sim.minus (sim.times (weight_read sim hu hs) (square_read sim hv))
    (sim.times (weight_read sim hv ht) (square_read sim hu))

end

lemma energy_eq (i : q.Slot) : totalE (input (state q x i))=Lift.energy (state q x i) := by
  norm_num [totalE,Lift.energy,state,input,datum,num,Engine.sub,Engine.add,Engine.mul,
    Engine.byNat]

structure Enclosed (q : Layout) (j : Plan q.dim) (x : q.cells ℝ) : Prop where
  accepted : Pass q j
  interval : ∀ k, Holds bits (j.region k) (x k)
  solved : Root q x

theorem Pass.enclosed (h : Pass q j) : ∃ x, Enclosed q j x := by
  obtain ⟨x,hx,hf⟩ := h.exists
  exact ⟨x,h,hx,hf⟩

namespace Enclosed
variable (r₀ : Enclosed q j x)
include r₀

theorem reads (i : q.Slot) :
    Reads (Holds bits) (systemInput q j.region i) (input (state q x i)) := by
  rw [←as_input]
  exact read_input sim_ball r₀.interval i

theorem ready (i : q.Slot) : Ready (state q x i) := by
  obtain ⟨hh,hg,hc,hv,hz,_⟩ := r₀.accepted.valid i
  have u := r₀.reads i
  have h₀ := pos_of_check u.V hv
  have h₁ := pos_of_check (sim_ball.minus u.g u.h) hg
  have h₂ := pos_of_check (sim_ball.minus (sim_ball.nat 1) (sim_ball.times u.z u.z)) hz
  refine ⟨possible rfl rfl rfl (pos_of_check u.h hh) (sub_pos.mp h₁)
    (pos_of_check u.Λ hc) h₀ ?_ (balance_ok i) (shape_ok r₀.solved i),rfl,rfl,rfl,h₀⟩
  norm_num [input,num,Engine.sub,Engine.mul] at h₂
  linarith only [h₂]

theorem negative (i : q.Slot) : Lift.energy (state q x i)<0 := by
  obtain ⟨_,_,_,_,_,he⟩ := r₀.accepted.valid i
  rw [←energy_eq]
  have h := pos_of_check (sim_ball.minus (sim_ball.nat 0) (energy_read sim_ball (r₀.reads i))) he
  simpa [num,Engine.sub] using h

end Enclosed

end Batch

end Cluster

end ProofBox

end Program

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
