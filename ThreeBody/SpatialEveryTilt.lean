module

public import ThreeBody.SpatialEveryThirteen

/-! # Lower observation order away from the two exceptional directions -/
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

/-- At a nonperpendicular collision the additional nodal exclusion is
only needed when the partners are unequal. -/
theorem nine_orbit (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (j : Sight M (M.energyOf P V) D f t d)
    (hz : ⟪jacobi M f t,d⟫≠0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f t) d) :
    (t∈F ∧ Nine (inertiaAt M f) t (inertiaAt M g) t) ↔
      FixedOrbit M P V Q W D F f g := by
  constructor
  · rintro ⟨ht,h⟩
    obtain ⟨X,Z,u,hr,L,hh⟩ := h.determine j H K ht rfl he hz hn
    exact (history_start H ⟨X,Z,u,hr,L,hh.history⟩).orbit H K
  intro h
  obtain ⟨ht,hi⟩ := local_record H (h.record H K) j.here
  exact ⟨ht,j.nine_germ hi⟩

theorem thirteen_orbit (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (j : Sight M (M.energyOf P V) D f t d)
    (hz : ⟪jacobi M f t,d⟫≠0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f t) d) :
    (t∈F ∧ Jet 13 (inertiaAt M f) t (inertiaAt M g) t) ↔
      FixedOrbit M P V Q W D F f g := by
  rw [←nine_orbit H K he j hz hn]
  exact and_congr_right (fun ht => j.jet_iff_nine H K ht)

theorem thirteen_start (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (he : M.energyOf Q W=M.energyOf P V) (j : Sight M (M.energyOf P V) D f t d)
    (hz : ⟪jacobi M f t,d⟫≠0) (hn : M.m₂≠M.m₃ → ¬Nodal (jacobi M f t) d) :
    (t∈F ∧ Jet 13 (inertiaAt M f) t (inertiaAt M g) t) ↔ FixedStart M P V Q W :=
  (thirteen_orbit H K he j hz hn).trans ⟨FixedOrbit.start,fun h => h.orbit H K⟩

end ThreeBody.Space.Tidal.LongRange.Impact
