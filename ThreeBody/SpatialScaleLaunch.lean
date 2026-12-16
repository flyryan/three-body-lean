module

public import ThreeBody.SpatialScaleTransport

/-! # Six rational comparisons on the two input states -/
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

structure Launch where
  weights : ThreeValues ℚ
  gravity : ℚ
  sites : Exact.List3
  rates : Exact.List3
  deriving DecidableEq, Repr

namespace Launch

def valid (X : Launch) : Prop :=
  0 < X.weights.1 ∧ 0 < X.weights.2.1 ∧ 0 < X.weights.2.2 ∧
    0 < X.gravity ∧ Exact.valid X.sites

instance valid_dec (X : Launch) : Decidable X.valid := by
  unfold valid
  infer_instance

def physical (X : Launch) (h : X.valid) : Masses :=
  ⟨X.weights.1,X.weights.2.1,X.weights.2.2,X.gravity,
    Rat.cast_pos.mpr h.1,Rat.cast_pos.mpr h.2.1,Rat.cast_pos.mpr h.2.2.1,
    Rat.cast_pos.mpr h.2.2.2.1⟩

def position (X : Launch) := Exact.lift X.sites
def velocity (X : Launch) := Exact.lift X.rates

lemma ordinary {X : Launch} (h : X.valid) : Sundman.ordinary X.position :=
  (Exact.valid_iff _).mp h.2.2.2.2

def table (X : Launch) (k : Naming) : Values ℚ :=
  ⟨reorder k X.weights,X.gravity,Exact.terms (reorder k X.sites) (reorder k X.rates)⟩

theorem table_eq {X : Launch} (h : X.valid) (k : Naming) :
    readReal (X.table k) =
      values (k.body (X.physical h)) (k.apply X.position) (k.apply X.velocity) := by
  unfold readReal table
  rw [Exact.terms_cast,reorder_lift,reorder_lift]
  cases k <;> rfl

end Launch

instance match_dec (x y : Values ℚ) : Decidable (matchAt x y) := by
  unfold matchAt
  infer_instance

def tryName (X Y : Launch) (k : Naming) : Bool :=
  decide (matchAt (X.table .abc) (Y.table k))

def names : List Naming := [.abc,.bca,.cab,.acb,.bac,.cba]

lemma all_names (k : Naming) : k ∈ names := by
  cases k <;> decide

def fits (X Y : Launch) : Bool := names.any (tryName X Y)

theorem fits_iff {X Y : Launch} (hx : X.valid) (hy : Y.valid) :
    fits X Y = true ↔ SameStart (X.physical hx) (Y.physical hy)
      X.position X.velocity Y.position Y.velocity := by
  simp only [fits,List.any_eq_true,all_names,true_and,tryName,decide_eq_true_eq,name_iff]
  apply exists_congr
  intro k
  rw [←read_match,Launch.table_eq hx,Launch.table_eq hy]
  rfl

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
