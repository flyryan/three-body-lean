module

public import Mathlib.Topology.Algebra.Module.Cardinality
public import ThreeBody.SpatialScaleCoincidences

/-! # A simultaneous one-time observation for any countable catalogue -/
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

/-- One entry of a catalogue. No bounds, arithmetic restriction or
special future are required for the trajectory. -/
structure Entry where
  mass : Masses
  position : Triple3
  velocity : Triple3
  domain : Set ℝ
  path : ℝ → Triple3
  ordinary : Sundman.ordinary position
  maximal : MaximalFlight mass position velocity domain path

namespace Entry

def readAt (x : Entry) := inertiaAt x.mass x.path

def same (x y : Entry) := Signal.SameRecord x.mass y.mass x.domain y.domain x.path y.path

def falseDates (x y : Entry) :=
  {t | t ∈ x.domain ∩ y.domain ∧ x.readAt t=y.readAt t ∧ ¬x.same y}

lemma countable (x y : Entry) : (x.falseDates y).Countable := by
  by_cases h : x.same y
  · simp [falseDates,h]
  apply Set.Countable.mono _ (countable_coincidences x.maximal y.maximal x.ordinary y.ordinary h)
  intro u hu
  exact ⟨hu.1,hu.2.1⟩

lemma finite (x y : Entry) {A : Set ℝ} (ha : IsCompact A) (hd : A ⊆ x.domain ∩ y.domain) :
    (A ∩ x.falseDates y).Finite := by
  by_cases h : x.same y
  · simp [falseDates,h]
  exact (finite_on x.maximal y.maximal x.ordinary y.ordinary h ha hd).subset
    fun _ ht => ⟨ht.1,ht.2.1,ht.2.2.1⟩

end Entry

variable {ι : Type*}

/-- Except at countably many times, a single exact scalar reading
distinguishes every pair of different size records simultaneously.
The catalogue must be fixed before choosing a time. -/
theorem catalogue [Countable ι] (T : ι → Entry) :
    ∃ A : Set ℝ, A.Countable ∧ Dense Aᶜ ∧
      ∀ t ∉ A, ∀ i j, t ∈ (T i).domain ∩ (T j).domain →
        ((T i).readAt t=(T j).readAt t ↔ (T i).same (T j)) := by
  let A := ⋃ i, ⋃ j, (T i).falseDates (T j)
  have ha : A.Countable := Set.countable_iUnion fun i =>
    Set.countable_iUnion fun j => (T i).countable (T j)
  refine ⟨A,ha,ha.dense_compl ℝ,?_⟩
  intro t ht i j hd
  refine ⟨fun he => ?_,fun hh => hh.size hd.1⟩
  by_contra hn
  exact ht (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hd,he,hn⟩⟩)

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
