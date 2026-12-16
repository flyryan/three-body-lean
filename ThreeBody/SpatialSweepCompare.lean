module

public import ThreeBody.SpatialSweepLift

/-! # The exact order-17 decision for any proposed solution -/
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

lemma same.all_orders (h : x.same y) (n : ℕ) : x.agrees y n := by
  refine jet_of_near (p:=x.size) (q:=y.size) ?_ n
  filter_upwards [x.valid.flight.isOpen.mem_nhds x.inside] with u hu
  exact SameOrbit.size h hu

namespace View
variable (j : x.View) (k : y.View)

lemma common_energy (h : x.matched y n) :
    Sight k.mass (j.mass.energyOf j.start j.speed) y.life k.path t k.ray := by
  rw [←j.energy_eq,←h.2.1,k.energy_eq]
  exact k.site

lemma together (h : x.matched y 15) :
    ∃ α, DuoPlus j.mass k.mass (j.mass.energyOf j.start j.speed)
      x.life j.path j.ray y.life k.path k.ray t α :=
  Site.fifteen_data j.site (j.common_energy k h) j.valid k.valid
    (j.compare k (h.mono (by decide))).outer (j.transport k h.1)

include k in
lemma high (h : x.matched y 15)
    (ht : 0 ≤ j.site.cell.second) (hv : j.site.cell.turn≠0) : x.same y := by
  obtain ⟨_,l⟩ := j.together k h
  have hm := l.positive_ratio hv ht
  have hh := lift_sweep j.valid k.valid j.site k.site (j.guard k h) (j.transport k h.1) hm hv
  rw [←j.size_eq,←k.size_eq] at hh
  exact j.same_ratio k ⟨hh,h.2⟩ hm

include k in
/-- Once the totals and first sixteen orders agree, order 17 separates
distinct orbits exactly when the squared direction cosine is changing. -/
theorem decision (h : x.matched y 16) :
    x.agrees y 17 ↔ x.same y ∨ j.site.cell.turn=0 := by
  obtain ⟨_,l⟩ := j.together k (h.mono (by decide))
  have hh := (j.transport k h.1).seventeen j.valid k.valid
    (regular_launch j.valid) (regular_launch k.valid) l.j l.k l.outer
  rw [←j.size_eq,←k.size_eq] at hh
  change x.agrees y 17 ↔ _ at hh
  refine ⟨fun he => (l.ratio_or_level (hh.mp he)).imp_left (j.same_ratio k h),?_⟩
  rintro (hs|hz)
  · exact hs.all_orders 17
  exact hh.mpr (l.level_rate hz)

end View
end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
