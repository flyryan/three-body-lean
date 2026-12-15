module

public import ThreeBody.SpatialPassageExclusion

/-! # A finite observation that bounds both limiting integrals of the pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Passage
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

open RadialPhase (Clock instant lenz pairing)
open Average (minima minima_top at_minima)
variable {m : ℕ}
open Bounds (energy_rate)
variable {c : Bounds M}

lemma cost_of_transfer (h : c.Arc f T t) :
    specific M (f T) (deriv f T) - c.tail c.work (f T) ≤ specific M (f t) (deriv f t) ∧
    ‖spin (f t) (deriv f t)‖ ≤ ‖spin (f T) (deriv f T)‖ + c.tail c.torque (f T) := by
  have hh := h.transfer (m:=fun u => specific M (f u) (deriv f u)) c.work_pos.le (by
    intro s hs
    refine ⟨_,energy_rate (h.zone s hs) (h.velocity s hs) (h.force s hs),?_⟩
    rw [Real.norm_eq_abs]
    exact (h.zone s hs).work_le (h.restrict hs).bound.le)
  rw [Real.norm_eq_abs] at hh
  constructor
  · linarith only [(abs_le.mp hh).1,c.cost_nonneg c.work_pos.le (f t)]
  linarith only [h.spin_change,c.cost_nonneg c.torque_pos.le (f t),
    norm_sub_norm_le (spin (f t) (deriv f t)) (spin (f T) (deriv f T))]

/-- Two extra inequalities at a single observation certify bounds on
the limiting binary's energy and spin. -/
structure Reading (c : Bounds M) (P Z : Triple3) (a b : ℝ) : Prop where
  check : c.Check P Z
  positive : 0 ≤ a
  energy : -a ≤ specific M P Z - c.tail c.work P
  turn : ‖spin P Z‖ + c.tail c.torque P ≤ b

theorem envelope (H : MaximalFlight M Q V D f) (ht : T ∈ D)
    (hr : Reading c (f T) (deriv f T) a b) : Envelope M f a b := by
  refine ⟨hr.positive,?_⟩
  filter_upwards [eventually_ge_atTop T] with t hs
  have hu := hr.check.extend H ht (hr.check.forever ht H hs) hs
  obtain ⟨h₁,h₂⟩ := cost_of_transfer hu
  exact ⟨hr.energy.trans h₁,h₂.trans hr.turn⟩

end Tidal.Passage

end ThreeBody.Space
