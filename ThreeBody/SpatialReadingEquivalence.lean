module

public import ThreeBody.SpatialReadingShort

/-! # An unknown competing pair and a complete comparison through order thirteen -/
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
variable {q : ℝ → ℝ} {α β γ δ ε : ℝ} {A₁ A₂ : Imprint} {r₁ r₂ v₁ v₂ : ℝ}

/-- The competitor need only be defined at the comparison date.
Both the date and the body parameters may differ between the records. -/
theorem observation_orders (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : s∈D) (ht : t∈F) (hc : ¬Sundman.ordinary (f s)) :
    (Jet 10 (inertiaAt M f) s (inertiaAt N g) t ↔ Matches (inertiaAt M f) s (inertiaAt N g) t) ∧
    (Jet 11 (inertiaAt M f) s (inertiaAt N g) t ↔ Matches (inertiaAt M f) s (inertiaAt N g) t) ∧
    (Jet 12 (inertiaAt M f) s (inertiaAt N g) t ↔ Eight (inertiaAt M f) s (inertiaAt N g) t) ∧
    (Jet 13 (inertiaAt M f) s (inertiaAt N g) t ↔ Nine (inertiaAt M f) s (inertiaAt N g) t) := by
  have j := recordAt H (regular_launch H) hs
  have k := recordAt K (regular_launch K) ht
  obtain ⟨A,b,v,hp,ha⟩ := observations H hs hc
  have hh := any_thirteen H K hs ht hc
  by_cases ho : Sundman.ordinary (g t)
  · have he : ¬Pulse (inertiaAt N g) t A.residue := by
      intro h
      exact ha.ne' (tendsto_nhds_unique h.2 (bounded_sensor K.flight ht ho))
    have h₄ : ¬Jet 4 (inertiaAt M f) s (inertiaAt N g) t :=
      fun h => he (h.pulse j k ⟨ha,hp.2.2.residue⟩)
    have h₇ : ¬Matches (inertiaAt M f) s (inertiaAt N g) t :=
      fun h => he (h.pulse ⟨ha,hp.2.2.residue⟩)
    exact ⟨iff_of_false (fun h => h₄ (h.mono (by decide))) h₇,
      iff_of_false (fun h => h₄ (h.mono (by decide))) h₇,
      iff_of_false (fun h => h₄ (h.mono (by decide))) (fun h => h₇ h.seven),hh⟩
  obtain ⟨B,c,w,hq,_⟩ := observations K ht ho
  obtain ⟨h₁,h₂,h₃⟩ := shorter j k hp hq ha
  exact ⟨h₁,h₂,h₃,hh⟩

theorem Site.twelve (j : Site M e D f s) (H : MaximalFlight M P V D f)
    (K : MaximalFlight N Q W F g) (ht : t∈F) :
    Jet 12 (inertiaAt M f) s (inertiaAt N g) t ↔ Eight (inertiaAt M f) s (inertiaAt N g) t :=
  (observation_orders H K j.here ht ((labels_split f s).mpr (Or.inl j.zero))).2.2.1

theorem AxialEvent.twelve (j : AxialEvent M P V D f t d) (H : MaximalFlight M P V D f) :
    DeterminesAt 12 M P V D f t := by
  apply DeterminesAt.of_imp H j.here
  intro N Q W F g K ht hh
  exact (j.orbit H K).mp ⟨ht,(j.toSite.twelve H K ht).mp hh⟩

end ThreeBody.Space.Tidal.LongRange.Impact
