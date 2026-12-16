module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxExact
public import ThreeBody.SpatialAllRowsLeast

/-! # A lower bound for finite comparison of entire histories -/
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


/-- Even knowing the observation is at a binary collision, a test of
whole-graph equality using a prefix must reach at least order 24. -/
theorem Controls.twenty_four (h : Controls n) : 24 ≤ n := by
  obtain ⟨M,N,_,_,_,hl⟩ := Program.ProofBox.twenty_three true 1 one_pos
  obtain ⟨_,_,_,_,_,_,_,w⟩ := hl.exists
  exact h.lower w.count.two.1 w.count.two.2.2.1.1 w.count.separate

theorem least_orders :
    ∃ c u : ℕ, 24 ≤ c ∧ c ≤ u ∧
      (∀ n, Controls n ↔ c ≤ n) ∧ (∀ n, Universal n ↔ u ≤ n) := by
  obtain ⟨c,u,_,hle,hc,hu⟩ := least
  exact ⟨c,u,Controls.twenty_four ((hc c).mpr le_rfl),hle,hc,hu⟩

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
