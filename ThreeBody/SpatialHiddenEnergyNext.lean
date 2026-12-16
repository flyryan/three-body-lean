module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxFreeRule

/-! # The next two-sided term in the energy examples -/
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
open scoped Program.ProofBox
open Enclosures
variable {side : Bool} {x₀ : Point 12}

def nextFloor (side : Bool) : ℤ := if side then -797455 else -41725103

def nextGap {T : Type} [Engine T] (x₀ : Fin 12 → T) :=
  Engine.sub (halfBatch (firstInput x₀) 28 28) (halfBatch (secondInput x₀) 28 28)

/-- Include one more even order in the integer checks, keeping exactly
the same two systems of equations and the same two enclosing boxes. -/
def Extra (j : Plan 12) (side : Bool) : Prop :=
  reaches (10^15) (nextFloor side) (nextGap j.region)

instance extraDec (j : Plan 12) (side : Bool) : Decidable (Extra j side) := by
  unfold Extra
  infer_instance

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

theorem extra_opposite : Extra Opposite.plan true := by decide +kernel
theorem extra_moderate : Extra Comparable.plan false := by decide +kernel

/-- The new coefficient refers to the very same root as the gap at 26. -/
lemma joint {j : Plan 12} (h : Pass j side) (he : Extra j side) :
    ∃ x₀, Root side x₀ ∧ reached (10^15) (nextFloor side) (nextGap x₀) := by
  obtain ⟨x,hx,hf⟩ := solve (by decide) h.fits h.center h.columns
  refine ⟨x,⟨hf,fun i => reaches_sound (hx i) (h.margins.1 i),?_⟩,?_⟩
  · apply reaches_sound _ h.margins.2
    exact sim_ball.minus
      (sim_ball.halfAgree (first_read sim_ball hx) (by decide : 26≤26))
      (sim_ball.halfAgree (second_read sim_ball hx) (by decide : 26≤26))
  apply reaches_sound _ he
  exact sim_ball.minus
    (sim_ball.halfAgree (first_read sim_ball hx) (by decide : 28≤28))
    (sim_ball.halfAgree (second_read sim_ball hx) (by decide : 28≤28))

theorem both (side : Bool) :
    ∃ x₀, Root side x₀ ∧ reached (10^15) (nextFloor side) (nextGap x₀) := by
  cases side
  · exact joint Comparable.accepted extra_moderate
  exact joint Opposite.accepted extra_opposite
end Hidden

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
