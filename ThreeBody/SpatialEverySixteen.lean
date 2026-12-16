module

public import ThreeBody.SpatialEveryOrder

/-! # Explicit observation order, initial states and the full motion -/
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

lemma jet_of_near {q : ℝ → ℝ} (h : p =ᶠ[𝓝 t] q) (n : ℕ) : Jet n p t q t := by
  have hl : Tendsto (fun u : ℝ => t+u^3) (𝓝 0) (𝓝 t) := by
    simpa using (show Continuous (fun u : ℝ => t+u^3) by fun_prop).continuousAt (x:=0) |>.tendsto
  have he : chart p t =ᶠ[𝓝 0] chart q t := h.comp_tendsto hl
  exact fun i _ => he.iteratedDeriv_eq i

lemma chart_record (h : Signal.SameRecord M N D F f g)
    (H : MaximalFlight M P V D f) (ht : t∈D) (n : ℕ) :
    t∈F ∧ Jet n (inertiaAt M f) t (inertiaAt N g) t := by
  obtain ⟨hu,he⟩ := local_record H h ht
  exact ⟨hu,jet_of_near he n⟩

/-- The candidate need only exist on the given date. Any one collision
of the observed system works. The two mass lists, gravity and energy
are fixed. -/
theorem sixteen_orbit (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈F ∧ Jet 16 (inertiaAt M f) t (inertiaAt M g) t) ↔
      FixedOrbit M P V Q W D F f g := by
  refine ⟨fun h => ?_,fun h => chart_record (h.record H K) H ht _⟩
  have a : Tested 16 M P V Q W D F f g t := ⟨H,K,he,⟨ht,h.1⟩,h.2⟩
  exact (a.any_pair hb).orbit H K

theorem sixteen_start (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈F ∧ Jet 16 (inertiaAt M f) t (inertiaAt M g) t) ↔ FixedStart M P V Q W :=
  (sixteen_orbit H K he ht hb).trans ⟨FixedOrbit.start,fun h => h.orbit H K⟩

theorem sixteen_named (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (ht : t∈D) (hb : ¬Sundman.ordinary (f t))
    (hab : M.m₁≠M.m₂) (hac : M.m₁≠M.m₃) (hbc : M.m₂≠M.m₃) :
    (t∈F ∧ Jet 16 (inertiaAt M f) t (inertiaAt M g) t) ↔ Together P V Q W D F f g :=
  (sixteen_orbit H K he ht hb).trans
    ⟨fun h => h.named hab hac hbc,fun h => ⟨.abc,rfl,h⟩⟩

theorem sixteen_same (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (ht : t∈D) (hb : ¬Sundman.ordinary (f t)) :
    (t∈F ∧ Jet 16 (inertiaAt M f) t (inertiaAt M g) t) ↔
      SameOrbit M M P V Q W D F f g :=
  ⟨fun h => ((sixteen_orbit H K he ht hb).mp h).same,
    fun h => chart_record (h.start.record H K (regular_launch H) (regular_launch K)) H ht _⟩

end ThreeBody.Space.Tidal.LongRange.Impact
