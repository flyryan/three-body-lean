module

public import ThreeBody.SpatialSweepAngle

/-! # Order 17 separates a tie exactly when the squared direction cosine is changing -/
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

/-- Every launch with the same measured derivatives, energy and
angular momentum magnitude has the same physical orbit. -/
def Identified (x : Trial t) (n : ℕ) :=
  ∀ y : Trial t, x.matched y n → x.same y

/-- The angle condition is imposed only on the observed collision.
The rival launch can have different masses, labels and gravity. -/
def Sweeping (x : Trial t) : Prop :=
  x.hit ∧ ∃ j : x.View, deriv j.site.cosineSq t≠0

def NearLine (x : Trial t) : Prop :=
  x.hit ∧ ∃ j : x.View, deriv j.site.cosineSq t≠0 ∧ 1/3 ≤ j.site.cosineSq t

theorem decision (hx : x.hit) (j : x.View) (h : x.matched y 16) :
    x.agrees y 17 ↔ x.same y ∨ deriv j.site.cosineSq t=0 := by
  obtain ⟨k⟩ := y.view (h.1.hit (by decide) hx)
  rw [j.decision k h,←not_iff_not]
  simp only [not_or,←ne_eq,j.site.sweep_iff]

theorem Sweeping.unique (hs : x.Sweeping) : x.Identified 17 := by
  obtain ⟨hx,j,hj⟩ := hs
  intro y h
  exact ((decision hx j (h.mono (by decide))).mp h.1).resolve_right hj

theorem NearLine.unique (hs : x.NearLine) : x.Identified 15 := by
  obtain ⟨hx,j,hj,ha⟩ := hs
  intro y h
  obtain ⟨k⟩ := y.view (h.1.hit (by decide) hx)
  exact j.high k h (j.site.high_iff.mpr ha) (j.site.sweep_iff.mpr hj)

theorem Identified.with_one (h : x.Identified n) (hn : 13≤n) (hx : x.hit)
    (hm : x.moving) (ha : x.agrees y n) (he : y.energy=x.energy ∨ y.spin=x.spin) :
    x.same y := h y (Trial.with_one hx hm ha hn he)

theorem Identified.free (h : x.Identified n) (hn : 13≤n) (hx : x.SignalTest)
    (ha : x.agrees y n) : x.same y := h y (hx.force ha hn)

/-- In the zero angular momentum class the seventeenth derivative
cannot distinguish any pair that still matches through sixteen. -/
theorem no_spin (hx : x.hit) (hz : x.spin=0) (h : x.matched y 16) : x.matched y 17 := by
  obtain ⟨j⟩ := x.view hx
  have hm := j.site.spin_flat j.valid (j.spin_eq.symm.trans hz)
  obtain ⟨k⟩ := y.view (h.1.hit (by decide) hx)
  exact ⟨(j.decision k h).mpr (Or.inr hm),h.2⟩

end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact
