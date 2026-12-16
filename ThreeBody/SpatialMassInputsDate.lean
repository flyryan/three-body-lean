module

public import ThreeBody.SpatialPrescribedOrderFour
public import ThreeBody.SpaceSturmOrder

/-! # The executable answer applies at any prescribed first collision date -/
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

variable {a₀ b₀ c₀ : ℚ}

theorem order_date (ha : M.m₁=(a₀:ℝ)) (hb : M.m₂=(b₀:ℝ)) (hc : M.m₃=(c₀:ℝ))
    (ht : 0<t) (n : ℕ) :
    ¬Dates.Tie M n t ↔ order a₀ b₀ c₀ ≤ n :=
  (Dates.first_iff M n ht).symm.trans (order_ok ha hb hc n)

theorem least (ha : M.m₁=(a₀:ℝ)) (hb : M.m₂=(b₀:ℝ)) (hc : M.m₃=(c₀:ℝ))
    (ht : 0<t) :
    IsLeast {n : ℕ | ¬Dates.Tie M n t} (order a₀ b₀ c₀) :=
  ⟨(order_date ha hb hc ht _).mpr le_rfl,fun _ h => (order_date ha hb hc ht _).mp h⟩

/-- Values needed from the real masses after placing a heaviest one first. -/
def ratio (M : Masses) : ℝ := M.m₁/(M.m₂+M.m₃)
def splitSq (M : Masses) : ℝ := (Flyout.left M-Flyout.right M)^2

theorem level_rule {k₀ r₀ : ℚ}
    (hk : Resolution.curvature (heaviest M)=k₀) (hr : Resolution.offset (heaviest M)=r₀) (n : ℕ) :
    Suffices M n ↔ level k₀ r₀≤n := by
  have hp : 0<(r₀:ℝ) := hr ▸ offset_pos (heaviest M)
  rw [rational_test,hk,hr,level_ok _ _ hp]

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
