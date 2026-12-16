module

public import ThreeBody.SpatialAxialResolve

/-! # Eight local numbers with none of the masses or gravity supplied -/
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
open Flyout (left right innerMass)
open BoundedPair (binding)

/-- The *same* eight numbers work against every candidate. -/
def EightAlone (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) (s : ℝ) : Prop :=
  ∃ z b, Augmented z b (inertiaAt M f) s ∧
    ∀ {N : Masses} {Q W : Triple3} {F : Set ℝ} {g : ℝ → Triple3},
      MaximalFlight N Q W F g →
      ((s∈F ∧ Augmented z b (inertiaAt N g) s) ↔ SameOrbit M N P V Q W D F f g)

namespace AxialEvent
variable (j : AxialEvent M P V D f s d)
include j

theorem start (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ht : s∈F) (mt : Eight (inertiaAt M f) s (inertiaAt N g) s) :
    SameStart M N P V Q W := by
  obtain ⟨r,B,v,hr,hg,L,_,hi⟩ := Scale.ambiguity K (regular_launch K) M.grav
  have he : inertiaAt N g =ᶠ[𝓝 s] inertiaAt B v := by
    filter_upwards [L.flight.isOpen.mem_nhds ht] with u hu
    exact hi hu
  exact (j.link H L hg.symm ht (mt.right he)).same_date.synced H hr

theorem orbit (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g) :
    (s∈F ∧ Eight (inertiaAt M f) s (inertiaAt N g) s) ↔ SameOrbit M N P V Q W D F f g := by
  refine ⟨fun h => (j.start H K h.1 h.2).orbit H K (regular_launch H) (regular_launch K),?_⟩
  intro h
  obtain ⟨hf,he⟩ := local_record H (h.start.record H K (regular_launch H) (regular_launch K)) j.here
  exact ⟨hf,j.eight_germ he⟩

theorem alone (H : MaximalFlight M P V D f) : EightAlone M P V D f s := by
  obtain ⟨z,b,hz⟩ := j.augmented
  refine ⟨z,b,hz,?_⟩
  intro N Q W F g K
  refine ⟨fun h => (j.orbit H K).mp ⟨h.1,z,b,hz,h.2⟩,?_⟩
  intro h
  obtain ⟨hf,he⟩ := local_record H (h.start.record H K (regular_launch H) (regular_launch K)) j.here
  exact ⟨hf,hz.transport he⟩

end AxialEvent

theorem EightAlone.identified (h : EightAlone M P V D f s) (H : MaximalFlight M P V D f)
    (hd : s∈D) : Identified M P V D f := by
  obtain ⟨z,b,hz,hh⟩ := h
  intro N Q W F g K _ he
  obtain ⟨hf,hg⟩ := local_record H he hd
  exact ((hh K).mp ⟨hf,hz.transport hg⟩).start

end ThreeBody.Space.Tidal.LongRange.Impact
