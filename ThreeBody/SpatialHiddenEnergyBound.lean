module

public import ThreeBody.SpatialAllRowsLeast
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeRule

/-! # Twenty-five orders can miss a difference of sign in the energy -/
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


namespace Hidden
open Program
open Program.ProofBox (Plan Point sim_ball reaches_sound solve reached reaches read_half stationary_term)
open Program.ProofBox.Free
open Enclosures
theorem lower (h : Controls n) : 26 ≤ n := by
  obtain ⟨x,hx⟩ := Opposite.exists_root
  obtain ⟨M,_,_,_,_,h₁⟩ := hx.possibleA.provide one_pos
  obtain ⟨N,_,_,_,_,h₂⟩ := hx.possibleB.provide one_pos
  obtain ⟨t,⟨_,_,_,_,j⟩,⟨_,_,_,_,l⟩⟩ := (h₁.and h₂).exists
  exact h.lower j.hit (y:=l.trial) (hx.match25 j l) (hx.split26 j l)

theorem least_orders :
    ∃ c u : ℕ, 26 ≤ c ∧ c ≤ u ∧
      (∀ n, Controls n ↔ c ≤ n) ∧ (∀ n, Universal n ↔ u ≤ n) := by
  obtain ⟨c,u,_,hle,hc,hu⟩ := least
  exact ⟨c,u,lower ((hc c).mpr le_rfl),hle,hc,hu⟩
end Hidden

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
