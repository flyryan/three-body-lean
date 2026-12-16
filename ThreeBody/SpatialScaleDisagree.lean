module

public import ThreeBody.SpatialScaleExamples

/-! # What a rejected scalar match means at every common date -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

variable {X Y : Launch}

/-- Two inequivalent launches in this inverse problem disagree in a
whole punctured neighborhood of every date in their common domain.
The neighborhood size is allowed to depend on both launches. -/
theorem disagreement (hx : X.valid) (hy : Y.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f)
    (K : MaximalFlight (Y.physical hy) Y.position Y.velocity F g)
    (hi : Identified (X.physical hx) X.position X.velocity D f)
    (ht : t ∈ D ∩ F) (hr : run X Y = .distinct) :
    ∀ᶠ u in 𝓝[≠] t, u ∈ D ∩ F ∧
      inertiaAt (X.physical hx) f u ≠ inertiaAt (Y.physical hy) g u := by
  have he : ∀ᶠ u in 𝓝[≠] t,
      inertiaAt (X.physical hx) f u ≠ inertiaAt (Y.physical hy) g u := by
    by_contra h
    have hs := Signal.from_samples H K (Launch.ordinary hx) (Launch.ordinary hy) ht h
    exact (rejected hx hy).mp hr (hi K (Launch.ordinary hy) hs)
  exact (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
    ((H.flight.isOpen.inter K.flight.isOpen).mem_nhds ht))).and he

/-- No interval of a false match is possible, even if just one outcome
is supplied. The difference can be extremely small. -/
theorem everywhere (hx : X.valid) (hy : Y.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f)
    (K : MaximalFlight (Y.physical hy) Y.position Y.velocity F g)
    (ho : Outcome D f) (hc : Contacts f)
    (ht : t ∈ D ∩ F) (hr : run X Y = .distinct) :
    ∀ᶠ u in 𝓝[≠] t, u ∈ D ∩ F ∧
      inertiaAt (X.physical hx) f u ≠ inertiaAt (Y.physical hy) g u :=
  disagreement hx hy H K (recurrent_identified H ho hc) ht hr

namespace Example

theorem two_checks :
    ∃ D f, MaximalFlight (base.physical base_ok) base.position base.velocity D f ∧
      Outcome D f ∧ Contacts f ∧
      ∀ (Y : Launch) (hy : Y.valid), ∃ F g,
        MaximalFlight (Y.physical hy) Y.position Y.velocity F g ∧
        (run base Y = .equivalent ↔
          Signal.SameRecord (base.physical base_ok) (Y.physical hy) D F f g) ∧
        (run base Y = .distinct → ∀ t ∈ D ∩ F, ∀ᶠ u in 𝓝[≠] t,
          inertiaAt (base.physical base_ok) f u ≠ inertiaAt (Y.physical hy) g u) := by
  obtain ⟨D,f,H,ho,hc⟩ := certified
  refine ⟨D,f,H,ho,hc,?_⟩
  intro Y hy
  obtain ⟨F,g,K⟩ := spatial (Y.physical hy) Y.position Y.velocity (Launch.ordinary hy)
  exact ⟨F,g,K,recurrent base_ok hy H K ho hc,
    fun hr _ ht => (everywhere base_ok hy H K ho hc ht hr).mono (fun _ hu => hu.2)⟩

end Example

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
