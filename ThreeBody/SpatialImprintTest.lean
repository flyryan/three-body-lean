module

public import ThreeBody.SpatialImprintFrame

/-! # One observation versus the entire orbit for any masses and gravity on the other side -/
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

/-- Conditions at one collision of the first motion. They require no
surrounding sequence of collisions and no specified escape. -/
def Isolating (M : Masses) (P V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) (s : ℝ) :=
  s ∈ D ∧ lengthAt f s=0 ∧ ∃ h a,
    Rigid (inertiaAt M f) s M (M.energyOf P V) h (spinSquare M P V) a ∧
      (spinSquare M P V=0 ∨ a=2)

lemma Isolating.agreement (hs : Isolating M P V D f s)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ht : s∈F) (mt : Matches (inertiaAt M f) s (inertiaAt N g) s) :
    SameStart M N P V Q W := by
  obtain ⟨r,B,v,hr,hg,L,_,hi⟩ := Scale.ambiguity K (regular_launch K) M.grav
  have he : inertiaAt N g =ᶠ[𝓝 s] inertiaAt B v := by
    filter_upwards [L.flight.isOpen.mem_nhds ht] with u hu
    exact hi hu
  obtain ⟨hd,hc,h,a,hk,hz⟩ := hs
  have h₁ := single_link H L hk hz hg.symm hd hc ht (mt.right he)
  exact h₁.same_date.synced H hr

/-- Matching one seven-number reading is equivalent to matching the
whole initial state. Even gravity can be unknown to the competitor. -/
theorem Isolating.test (hs : Isolating M P V D f s)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g) :
    (s∈F ∧ Matches (inertiaAt M f) s (inertiaAt N g) s) ↔ SameStart M N P V Q W := by
  refine ⟨fun h => hs.agreement H K h.1 h.2,fun h => ?_⟩
  obtain ⟨hf,he⟩ := local_record H (h.record H K (regular_launch H) (regular_launch K)) hs.1
  exact ⟨hf,same_packet H hs.1 hs.2.1 he⟩

theorem Isolating.orbit (hs : Isolating M P V D f s)
    (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g) :
    (s∈F ∧ Matches (inertiaAt M f) s (inertiaAt N g) s) ↔ SameOrbit M N P V Q W D F f g :=
  (hs.test H K).trans ⟨fun h => h.orbit H K (regular_launch H) (regular_launch K),
    SameOrbit.start⟩

theorem Isolating.identified (hs : Isolating M P V D f s) (H : MaximalFlight M P V D f) :
    Identified M P V D f := by
  intro N Q W F g K _ hh
  obtain ⟨hf,he⟩ := local_record H hh hs.1
  exact hs.agreement H K hf (same_packet H hs.1 hs.2.1 he)

theorem isolates_late (H : MaximalFlight M P V D f)
    (ho : Outcome D f) (hc : Contacts f) (hm : M.m₂=M.m₃) (hz : spinSquare M P V=0) :
    ∀ᶠ s in atTop, lengthAt f s=0 → Isolating M P V D f s := by
  filter_upwards [eventually_in ho,recurrent_rigid H ho hc hm] with s hs hr
  intro h₀
  obtain ⟨a,ha⟩ := hr h₀
  exact ⟨hs,h₀,_,_,ha,Or.inl hz⟩

end ThreeBody.Space.Tidal.LongRange.Impact
