module

public import ThreeBody.SpatialSweepReadings

/-! # A six-coefficient test for uniqueness with all masses unknown -/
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
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Double.Trial
variable {x y : Trial t}

/-- Computed from orders 0, 3, 4, 6, 10 and 13, energy and squared spin. -/
def angularTest (x : Trial t) :=
  let J := Sweep.readings x.size t
  Sweep.change J (Sweep.signed J x.energy x.spin)

/-- The sign of the second angular moment needs no higher orders. -/
def secondTest (x : Trial t) :=
  let J := Sweep.readings x.size t
  Sweep.moment J (Sweep.signed J x.energy x.spin)

theorem View.tests (j : x.View) :
    x.secondTest=j.site.cell.second ∧ x.angularTest=j.site.cell.turn := by
  unfold secondTest angularTest
  rw [j.size_eq,j.energy_eq,j.spin_eq]
  exact j.site.scanner j.valid

theorem observed_angle (j : x.View) :
    (0 ≤ x.secondTest ↔ 1/3 ≤ j.site.cosineSq t) ∧
    (x.angularTest≠0 ↔ deriv j.site.cosineSq t≠0) := by
  rw [j.tests.1,j.tests.2]
  exact ⟨j.site.high_iff,j.site.sweep_iff⟩

/-- Apply the test to a pair surviving through order sixteen. -/
theorem separates (hx : x.hit) (h : x.matched y 16) (hd : ¬x.same y) :
    ¬x.agrees y 17 ↔ x.angularTest≠0 := by
  obtain ⟨j⟩ := x.view hx
  obtain ⟨k⟩ := y.view (h.1.hit (by decide) hx)
  rw [j.decision k h,or_iff_right hd,j.tests.2]

theorem unique_high (hx : x.hit) (ht : x.angularTest≠0) (hh : 0 ≤ x.secondTest) :
    x.Identified 15 := by
  obtain ⟨j⟩ := x.view hx
  exact NearLine.unique ⟨hx,j,(observed_angle j).2.mp ht,(observed_angle j).1.mp hh⟩

theorem unique_sweep (hx : x.hit) (ht : x.angularTest≠0) :
    x.Identified 17 := by
  obtain ⟨j⟩ := x.view hx
  exact Sweeping.unique ⟨hx,j,(observed_angle j).2.mp ht⟩

/-- The test can be applied before looking at the seventeenth derivative.
A zero result leaves the entire order-16 list unchanged. -/
theorem identified_iff (hx : x.hit) :
    x.Identified 17 ↔ x.Identified 16 ∨ x.angularTest≠0 := by
  refine ⟨fun hi => ?_,fun h => h.elim
    (fun hh y hy => hh y (hy.mono (by decide))) (unique_sweep hx)⟩
  by_cases hz : x.angularTest=0
  · left
    intro y h
    by_contra hd
    have ht : x.agrees y 17 := by
      by_contra hn
      exact (separates hx h hd).mp hn hz
    exact hd (hi y ⟨ht,h.2⟩)
  exact Or.inr hz

end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
