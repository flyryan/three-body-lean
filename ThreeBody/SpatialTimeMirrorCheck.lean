module

public import ThreeBody.SpatialTimeMirrorOrbit

/-! # A test for global space-time symmetry at any binary collision -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Mirror
open Resolution

lemma SymmetricTrace.test (H : MaximalFlight M P V D f)
    (hs : s∈D) (h : Resolution.SymmetricTrace D (inertiaAt M f) s) :
    Test (inertiaAt M f) s := by
  have he := (symmetric_iff H hs).mp h
  exact ⟨he _ (by decide),he _ (by decide),he _ (by decide)⟩

/-- Three scalar equalities are equivalent to a single space-time symmetry
of the full orbit, including any other binary contacts. -/
theorem iff_test (H : MaximalFlight M P V D f) (hs : s∈D)
    (hc : ¬Sundman.ordinary (f s)) :
    Reversible M D f s ↔ Test (inertiaAt M f) s := by
  refine ⟨fun h => SymmetricTrace.test H hs h.trace,fun h => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,j⟩ := Window.exists H hs
  exact j.reverse H rfl hs (j.orbit H rfl hs hc h)

theorem iff_trace (H : MaximalFlight M P V D f) (hs : s∈D)
    (hc : ¬Sundman.ordinary (f s)) :
    Reversible M D f s ↔ Resolution.SymmetricTrace D (inertiaAt M f) s :=
  ⟨Reversible.trace,fun h => (iff_test H hs hc).mpr (SymmetricTrace.test H hs h)⟩

theorem nineteen (H : MaximalFlight M P V D f) (hs : s∈D)
    (hc : ¬Sundman.ordinary (f s)) (h : ¬Reversible M D f s) :
    Alternatives.Identifies 19 M P V D f s :=
  asymmetry H hs hc (mt (iff_trace H hs hc).mpr h)

theorem both (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (hs : s∈D) (ht : t∈F) (hc : ¬Sundman.ordinary (f s))
    (h : Jet 19 (inertiaAt M f) s (inertiaAt M g) t)
    (he : M.energyOf P V≠M.energyOf Q W) :
    Reversible M D f s ∧ Reversible M F g t := by
  obtain ⟨ha,hb⟩ := Resolution.all_odd H K hs ht hc h he
  have hg : ¬Sundman.ordinary (g t) := by
    let X : Trial s := ⟨M,P,V,D,f,H,hs⟩
    obtain ⟨j⟩ := X.view hc
    have hr : Renamed M P V f j.mass j.start j.speed j.path := Or.inl j.cycle
    rw [hr.inertia] at h
    exact (h.mono (by decide : 4≤19)).other_contact j.site.toSite
      (j.cycle.maximal H) K ht
  exact ⟨(iff_trace H hs hc).mpr (even_lifetime H hs ha),
    (iff_trace K ht hg).mpr (even_lifetime K ht hb)⟩

end Mirror
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
