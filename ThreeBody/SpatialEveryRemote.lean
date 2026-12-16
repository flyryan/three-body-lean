module

public import ThreeBody.SpatialEverySixteen

/-! # A collision can identify the initial data even when observed elsewhere -/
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

/-- A single collision at some date on the first orbit. It may precede
launch in the maximal regularized history. -/
def HasContact (D : Set ℝ) (f : ℝ → Triple3) : Prop :=
  ∃ t ∈ D, ¬Sundman.ordinary (f t)

theorem one_record (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (hb : HasContact D f) :
    Signal.SameRecord M M D F f g ↔ FixedOrbit M P V Q W D F f g := by
  obtain ⟨t,ht,hc⟩ := hb
  exact ⟨fun h => (sixteen_orbit H K he ht hc).mp (chart_record h H ht _),
    fun h => h.record H K⟩

/-- No escape, recurrence, alignment, nonzero slope, or prior knowledge
of the time or identity of the colliding pair is needed. The samples can
accumulate at any shared interior time. -/
theorem one_samples (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (hb : HasContact D f) (ht : t∈D∩F) :
    (∃ᶠ u in 𝓝[≠] t, inertiaAt M f u=inertiaAt M g u) ↔
      FixedOrbit M P V Q W D F f g := by
  refine ⟨fun h => (one_record H K he hb).mp
    (Signal.from_samples H K (regular_launch H) (regular_launch K) ht h),?_⟩
  intro h
  exact (((local_record H (h.record H K) ht.1).2).filter_mono nhdsWithin_le_nhds).frequently

/-- The order away from contact is uniform but unspecified. -/
theorem one_regular :
    ∃ n : ℕ, ∀ {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3} {t : ℝ},
      MaximalFlight M P V D f → MaximalFlight M Q W F g →
      M.energyOf Q W=M.energyOf P V → HasContact D f →
      t∈D∩F → Sundman.ordinary (f t) → Sundman.ordinary (g t) →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) t=iteratedDeriv i (inertiaAt M g) t) ↔
        FixedOrbit M P V Q W D F f g) := by
  obtain ⟨n,h⟩ := Signal.finite_record
  refine ⟨n,?_⟩
  intro M P V Q W D F f g t H K he hb ht hf hg
  exact (h H K (regular_launch H) (regular_launch K) ht hf hg).trans (one_record H K he hb)

/-- An initial-state version. The mass-preserving permutation and
common frame are tested directly at launch. -/
theorem one_launch :
    ∃ n : ℕ, ∀ {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3},
      MaximalFlight M P V D f → MaximalFlight M Q W F g →
      M.energyOf Q W=M.energyOf P V → HasContact D f →
      ((∀ i ≤ n, iteratedDeriv i (inertiaAt M f) 0=iteratedDeriv i (inertiaAt M g) 0) ↔
        FixedStart M P V Q W) := by
  obtain ⟨n,h⟩ := one_regular
  refine ⟨n,?_⟩
  intro M P V Q W D F f g H K he hb
  exact (h H K he hb ⟨H.flight.origin,K.flight.origin⟩ (regular_start H)
    (regular_start K)).trans ⟨FixedOrbit.start,fun j => j.orbit H K⟩

end ThreeBody.Space.Tidal.LongRange.Impact
