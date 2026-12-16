module

public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxExact

/-! # One more even order in the two certificates -/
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


namespace Resolution
open Program Program.ProofBox
open Enclosures
variable {side : Bool} {x₀ : Point 11}

def nextFloor (side : Bool) : ℤ := if side then 627491 else 540155

def nextGap {T : Type} [Engine T] (x₀ : Fin 11 → T) :=
  Engine.sub (halfBatch (firstInput x₀) 26 26) (halfBatch (secondInput x₀) 26 26)

/-- Include one more even order in the integer checks, keeping exactly
the same two systems of equations and the same two enclosing boxes. -/
def Extra (j : Plan 11) (side : Bool) : Prop :=
  reaches (10^15) (nextFloor side) (nextGap j.region)

instance extraDec (j : Plan 11) (side : Bool) : Decidable (Extra j side) := by
  unfold Extra
  infer_instance

set_option Elab.async false
set_option maxRecDepth 8096
set_option maxHeartbeats 6500000

theorem extra_positive : Extra Positive.plan true := by decide +kernel
theorem extra_negative : Extra Negative.plan false := by decide +kernel

/-- The new coefficient refers to the very same root as the gap at 24. -/
lemma joint {j : Plan 11} (h : Pass j side) (he : Extra j side) :
    ∃ x₀, Root side x₀ ∧ reached (10^15) (nextFloor side) (nextGap x₀) := by
  obtain ⟨x,hx,hf⟩ := solve (by decide) h.fits h.center h.columns
  refine ⟨x,⟨hf,fun i => reaches_sound (hx i) (h.margins.1 i),?_⟩,?_⟩
  · apply reaches_sound _ h.margins.2
    exact sim_ball.minus
      (sim_ball.halfAgree (first_read sim_ball hx) (by decide : 24≤24))
      (sim_ball.halfAgree (second_read sim_ball hx) (by decide : 24≤24))
  apply reaches_sound _ he
  exact sim_ball.minus
    (sim_ball.halfAgree (first_read sim_ball hx) (by decide : 26≤26))
    (sim_ball.halfAgree (second_read sim_ball hx) (by decide : 26≤26))

theorem both (side : Bool) :
    ∃ x₀, Root side x₀ ∧ reached (10^15) (nextFloor side) (nextGap x₀) := by
  cases side
  · exact joint Negative.accepted extra_negative
  exact joint Positive.accepted extra_positive

end Resolution

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
