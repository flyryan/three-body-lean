module

public import ThreeBody.SpatialScaleLaunch
public import ThreeBody.SpatialImprintFull

/-! # What the program decides about entire motions and scalar records -/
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

/-- Values refer to equivalence of the initial states modulo scale,
permutation and a common inertial frame. -/
inductive Result where
  | invalid | equivalent | distinct
  deriving DecidableEq, Repr

def run (X Y : Launch) : Result :=
  if X.valid ∧ Y.valid then
    if fits X Y then .equivalent else .distinct
  else .invalid

theorem invalid_iff (X Y : Launch) :
    run X Y = .invalid ↔ ¬(X.valid ∧ Y.valid) := by
  unfold run
  split <;> simp_all
  split <;> simp

variable {X Y : Launch}

theorem accepted (hx : X.valid) (hy : Y.valid) :
    run X Y = .equivalent ↔ SameStart (X.physical hx) (Y.physical hy)
      X.position X.velocity Y.position Y.velocity := by
  simp [run,hx,hy,fits_iff hx hy]

theorem rejected (hx : X.valid) (hy : Y.valid) :
    run X Y = .distinct ↔ ¬SameStart (X.physical hx) (Y.physical hy)
      X.position X.velocity Y.position Y.velocity := by
  rw [←accepted hx hy]
  simp only [run,hx,hy,and_self,ite_true]
  split <;> simp

theorem whole (hx : X.valid) (hy : Y.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f)
    (K : MaximalFlight (Y.physical hy) Y.position Y.velocity F g) :
    run X Y = .equivalent ↔ SameOrbit (X.physical hx) (Y.physical hy)
      X.position X.velocity Y.position Y.velocity D F f g :=
  (accepted hx hy).trans ⟨fun h => h.orbit H K (Launch.ordinary hx) (Launch.ordinary hy),
    SameOrbit.start⟩

/-- A positive answer is sound for the entire size graph for every valid
launch. The converse will require a hypothesis on the first trajectory. -/
theorem sound (hx : X.valid) (hy : Y.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f)
    (K : MaximalFlight (Y.physical hy) Y.position Y.velocity F g)
    (hr : run X Y = .equivalent) :
    Signal.SameRecord (X.physical hx) (Y.physical hy) D F f g :=
  ((accepted hx hy).mp hr).record H K (Launch.ordinary hx) (Launch.ordinary hy)

theorem complete_on (hx : X.valid) (hy : Y.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f)
    (K : MaximalFlight (Y.physical hy) Y.position Y.velocity F g)
    (hi : Identified (X.physical hx) X.position X.velocity D f) :
    run X Y = .equivalent ↔ Signal.SameRecord (X.physical hx) (Y.physical hy) D F f g :=
  ⟨sound hx hy H K,fun he => (accepted hx hy).mpr (hi K (Launch.ordinary hy) he)⟩

theorem recurrent (hx : X.valid) (hy : Y.valid)
    (H : MaximalFlight (X.physical hx) X.position X.velocity D f)
    (K : MaximalFlight (Y.physical hy) Y.position Y.velocity F g)
    (ho : Outcome D f) (hc : Contacts f) :
    run X Y = .equivalent ↔ Signal.SameRecord (X.physical hx) (Y.physical hy) D F f g :=
  complete_on hx hy H K (recurrent_identified H ho hc)

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
