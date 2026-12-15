module

public import ThreeBody.SpatialPassageSmall

/-! # A classical counterexample criterion from angular momentum and clearance -/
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
open Beyond (ratio combined)

/-- One classical trajectory carries the clearance, the quantitative Kepler
comparison, and the failure of the two individual speed limits together. -/
structure Witness (M : Masses) (r : ℝ) (Q V : Triple3) (f : ℝ → Triple3) : Prop where
  maximal : MaximalFlight M Q V univ f
  newton : Flyout.Classical M Q V univ f
  clearance : ∀ t, Newton.Apart (f t) r
  scattering : Scattering.Quantified M univ f
  lengths : LinearPair f
  speeds : ¬ (speedLimit f .AB ∧ speedLimit f .AC)
  unlisted : ¬ Individual.Listed f

lemma witness (H : MaximalFlight M Q V D f) (hd : 0 < r)
    (ha : ∀ t, t ∈ D ∧ Newton.Apart (f t) r) (h : Detection.Hyperbolic M D f)
    (hk : ‖initialSpin M Q V‖^2 < ratio M ^ 2 * gm M * r) :
    ∃! g, Witness M r Q V g := by
  have he : D = univ := eq_univ_of_forall fun t => (ha t).1
  subst D
  have hb := fun t => (ha t).2
  obtain ⟨X,Y,W,T,g⟩ := comparison H h
  have hc : ∀ᶠ t in atTop, combined M f t = initialSpin M Q V :=
    (eventually_ge_atTop (0:ℝ)).mono fun _ ht => conserved_from_launch H hd hb ht
  have hr : ∀ᶠ t in atTop, r ≤ ‖pair (f t)‖ := Eventually.of_forall fun t => (hb t).2.1
  obtain ⟨hs,hu⟩ := obstructs g hc hr hk
  refine ⟨f,⟨H,Flyout.classical H hd hb,hb,Scattering.quantified H h,
    regular_lengths g,hs,hu⟩,fun F hF => ?_⟩
  funext t
  exact ((H.longest _ _ _ hF.maximal.flight hF.maximal.position hF.maximal.velocity).2 (mem_univ t)).symm

end Tidal.Passage

end ThreeBody.Space
