module

public import ThreeBody.SpatialFourthLink

/-! # Determination of an entire Newtonian orbit without mass measurements -/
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
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}


namespace FourthBand
variable (j : FourthBand M P V D f t d)
include j

theorem start (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ht : t∈F)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (hn : Enough n M (jacobi M f t) (deriv (jacobi M f) t) d)
    (h : Jet n (inertiaAt M f) t (inertiaAt N g) t) :
    SameStart M N P V Q W := by
  obtain ⟨r,B,v,hb,hg,L,_,hi⟩ := Scale.ambiguity K (regular_launch K) M.grav
  have he : inertiaAt N g =ᶠ[𝓝 t] inertiaAt B v := by
    filter_upwards [L.flight.isOpen.mem_nhds ht] with u hu
    exact hi hu
  have hj : Jet n (inertiaAt M f) t (inertiaAt B v) t :=
    fun i hl => (h i hl).trans (jet_of_near he n i hl)
  rw [←hb.energy Q W,←spin_scale hb Q W] at hr
  exact (j.link H L hg.symm ht hr hn hj).synced H hb

/-- One collision suffices for every alternative in Guard. -/
theorem orbit (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hr : Guard M P V f t (N.energyOf Q W) (spinSquare N Q W))
    (hn : Enough n M (jacobi M f t) (deriv (jacobi M f) t) d) :
    (t∈F ∧ Jet n (inertiaAt M f) t (inertiaAt N g) t) ↔ SameOrbit M N P V Q W D F f g := by
  refine ⟨fun h => (j.start H K h.1 hr hn h.2).orbit H K (regular_launch H) (regular_launch K),?_⟩
  intro h
  exact chart_record (h.start.record H K (regular_launch H) (regular_launch K)) H j.here n

/-- The candidate can have different gravity, masses, energy, angular
momentum and collision pair. -/
theorem alone (H : MaximalFlight M P V D f)
    (hm : deriv (inertiaAt M f) t ≠ 0)
    (hs : Decisive (inertiaAt M f) t (signature M) (internal M (M.energyOf P V) f t)
      (√(marker M)) (spinSquare M P V) ∨ internal M (M.energyOf P V) f t=0)
    (hn : Enough n M (jacobi M f t) (deriv (jacobi M f) t) d) :
    DeterminesAt n M P V D f t := by
  intro N Q W F g K
  exact j.orbit H K (Or.inr ⟨hm,Or.inr (Or.inr hs)⟩) hn

end FourthBand

end ThreeBody.Space.Tidal.LongRange.Impact
