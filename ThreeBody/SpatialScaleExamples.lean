module

public import ThreeBody.SpatialScaleDecision

/-! # An exact orbit comparison and a change of one part in a billion -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

namespace Example

def base : Launch :=
  ⟨(1,1,1),245/968,
    ((7/4,0,0),(-1/2,0,0),(1/2,0,0)),
    ((1,0,0),(-25/132,0,0),(25/132,0,0))⟩

/-- Cycle the names, double the distances and speeds, move the x-axis to
the y-axis and add a common translation and velocity. -/
def moved : Launch :=
  ⟨(1/4,1/4,1/4),980/121,
    ((3,0,-2),(3,2,-2),(3,9/2,-2)),
    ((0,-91/66,4),(0,-41/66,4),(0,1,4))⟩

def change (x : ℚ) : Launch :=
  { moved with rates := ((0,-91/66,4),(0,-41/66,4),(0,1+x,4)) }

def bad : Launch :=
  { base with sites := ((0,0,0),(0,0,0),(1,0,0)) }

lemma base_ok : base.valid := by decide +kernel
lemma moved_ok : moved.valid := by decide +kernel
lemma change_ok (x : ℚ) : (change x).valid := moved_ok

theorem rejected_input : run base bad = .invalid := by decide +kernel

set_option maxRecDepth 4096 in
theorem equivalent : run base moved = .equivalent := by decide +kernel

set_option maxRecDepth 4096 in
theorem different : run base (change (1/10^9)) = .distinct := by decide +kernel

open Endpoint.LimitCase

lemma constants : base.physical base_ok = system := by
  apply masses_eq <;> norm_num [base,Launch.physical,system]

lemma points : base.position = positions := by
  simp [Launch.position,Exact.lift,Exact.vec,ThreeValues.map,base,positions,Ejection.Line.pt,neg_div]

lemma speeds : base.velocity = velocities := by
  simp [Launch.velocity,Exact.lift,Exact.vec,ThreeValues.map,base,velocities,Ejection.Line.pt,neg_div]

theorem certified :
    ∃ D f, MaximalFlight (base.physical base_ok) base.position base.velocity D f ∧
      Outcome D f ∧ Contacts f := by
  rw [constants,points,speeds]
  obtain ⟨D,f,H,ho,hc,_⟩ := identified_example
  exact ⟨D,f,H,ho,hc⟩

end Example

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
