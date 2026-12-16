module

public import ThreeBody.SpatialImprintRecurrent

/-! # Equivalent observations of any escaping motion with a recurrent pair -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}

/-- The order is independent of the number of close approaches,
the masses, the time of the first collision and the observation date. -/
theorem finite_motion :
    ∃ n : ℕ, ∀ {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ}
      {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M P V D f → MaximalFlight N Q W F g →
      Outcome D f → Contacts f → t ∈ D ∩ F →
      Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t =
        iteratedDeriv i (inertiaAt N g) t) ↔ SameStart M N P V Q W) ∧
      (SameStart M N P V Q W ↔ SameOrbit M N P V Q W D F f g) := by
  obtain ⟨n,h⟩ := identified_order
  refine ⟨n,?_⟩
  intro M N P V Q W D F f g t H K ho hc ht hf hg
  exact h H K (regular_launch H) (regular_launch K) (recurrent_identified H ho hc) ht hf hg

/-- This implication uses only scalar samples. The observation date
may itself be a binary collision. -/
theorem samples_motion (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Outcome D f) (hc : Contacts f) (ht : t ∈ D ∩ F) :
    (∃ᶠ u in 𝓝[≠] t, inertiaAt M f u = inertiaAt N g u) ↔ SameOrbit M N P V Q W D F f g :=
  Identified.samples (recurrent_identified H ho hc) H K (regular_launch H) (regular_launch K) ht

/-- The two scalar polynomials at each order are evaluated at the two
launches. The right side makes no reference to a trajectory or observation. -/
theorem finite_start :
    ∃ n : ℕ, ∀ {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3},
      MaximalFlight M P V D f → MaximalFlight N Q W F g →
      Outcome D f → Contacts f →
      ((∀ i ≤ n, (Signal.jet i).val ⟨M,P,V⟩ = (Signal.jet i).val ⟨N,Q,W⟩) ↔
        SameStart M N P V Q W) := by
  obtain ⟨n,h⟩ := Signal.finite_inputs
  refine ⟨n,?_⟩
  intro M N P V Q W D F f g H K ho hc
  exact (h H K (regular_launch H) (regular_launch K)).trans (recurrent_record_iff H K ho hc)

theorem eight_motion (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Outcome D f) (hc : Contacts f) :
    FrequentlyEight M N f g F Eq ↔ SameOrbit M N P V Q W D F f g :=
  (eight_start H K ho hc).trans ⟨fun h => h.orbit H K (regular_launch H) (regular_launch K),
    SameOrbit.start⟩

end ThreeBody.Space.Tidal.LongRange.Impact
