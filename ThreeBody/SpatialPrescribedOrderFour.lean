module

public import ThreeBody.SpatialTimeMirrorCheck
public import ThreeBody.SpaceFlyoutCoulombImpactKnownArithmetic
public import ThreeBody.SpaceFlyoutCoulombImpactKnownFour

/-! # All four thresholds when the first collision date is known in advance -/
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


/-- For a prescribed waiting time, the observer can test for a tie
using just two dimensionless mass ratios. -/
theorem at_date (M : Masses) (n : ℕ) (ht : 0<t) :
    let k := Resolution.curvature (heaviest M)
    let r := Resolution.offset (heaviest M)
    (candidates k r).card≤10 ∧
      (¬Dates.Tie M n t ↔ 16≤n ∧ (20≤n ∨
        ∀ u∈candidates k r, ¬barrierTest n k r u)) := by
  dsimp only
  exact ⟨Locator.count _ _,(Dates.first_iff M n ht).symm.trans (rational_test M n)⟩

theorem all_four (G : ℝ) (hg : 0<G) (k : ℕ) :
    (∃ M : Masses, M.G=G ∧ ∀ t : ℝ, 0<t → ∀ n, (¬Dates.Tie M n t ↔ k≤n)) ↔
      k=16 ∨ k=18 ∨ k=19 ∨ k=20 := by
  rw [←all_cutoffs G hg k]
  constructor
  · rintro ⟨M,h,h'⟩
    exact ⟨M,h,fun n => (Dates.first_iff M n one_pos).trans (h' 1 one_pos n)⟩
  rintro ⟨M,h,h'⟩
  exact ⟨M,h,fun _ ht n => (Dates.first_iff M n ht).symm.trans (h' n)⟩

theorem eighteen (G : ℝ) (hg : 0<G) (t : ℝ) (ht : 0<t) (n : ℕ) :
    ¬Dates.Tie ⟨7000,41,59,G,by norm_num,by norm_num,by norm_num,hg⟩ n t ↔ 18≤n :=
  (Dates.first_iff _ n ht).symm.trans (cutoff_eighteen G hg n)

end Prescribed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
