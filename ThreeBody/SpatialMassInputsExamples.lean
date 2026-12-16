module

public import ThreeBody.SpatialMassInputsUnits
public import ThreeBody.SpaceSturmChecks

/-! # Certified examples at every first contact date in any mass units -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Prescribed
open Resolution Resolution.Locator

open ThreeBody.Space.RootSigns.Classify (order level level_ok order_ok)

/-- A complete result for every admissible pair of rational invariants.
The same value gives the exact worst-case order at every positive date. -/
theorem solver (q z : ℚ) (hg : 0<G) (ht : 0<t) :
    admissible q z=true ↔
    (∃ M : Masses, M.G=G ∧ ratio (heaviest M)=q ∧ splitSq (heaviest M)=z) ∧
    ∀ M : Masses, M.G=G → ratio (heaviest M)=q → splitSq (heaviest M)=z →
      IsLeast {n : ℕ | ¬Dates.Tie M n t} (shapeOrder q z) := by
  rw [admissible_iff q z hg]
  refine ⟨fun h => ⟨h,?_⟩,And.left⟩
  intro M _ hq hz
  exact ⟨(shape_date hq hz ht _).mpr le_rfl,fun _ h => (shape_date hq hz ht _).mp h⟩

theorem at_scale (hs : 0<s) (ht : 0<t)
    (ha : M.m₁=s*7000) (hb : M.m₂=s*41) (hc : M.m₃=s*59) (n : ℕ) :
    ¬Dates.Tie M n t ↔ 18≤n := by
  rw [←Dates.first_iff M n ht,←integer]
  apply units hs <;> norm_num [ha,hb,hc]

theorem three_four_five : order 3 4 5=16 := by decide +kernel

theorem unbalanced : order 1000000 1 1=16 := by decide +kernel

theorem quadratic_input : admissible 70 (1/31)=true ∧ shapeOrder 70 (1/31)=18 :=
  ⟨by decide +kernel,quadratic⟩

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
