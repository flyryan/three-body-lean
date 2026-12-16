module

public import ThreeBody.SpatialTwoDozenAngles

/-! # Launching the eight branches and restoring the requested mass order -/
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


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

/-- Positive energy and positive angular momentum, with ordinary data before
the assigned first binary collision. All three labels are restored. -/
structure Realizes (M : Masses) (i : Data) (X : Trial t) : Prop where
  system : X.mass=M
  first : Dates.First X
  global : X.life=univ
  spin : 0<X.spin
  energy : X.energy=Lift.energy i
  record : Parameters.signal X=Lift.record i

lemma Realizes.rotate (h : Realizes M i X) : Realizes (masses M) i (Dates.rotate X) := by
  refine ⟨congrArg masses h.system,h.first.rotate',h.global,?_,?_,?_⟩
  · change 0<spinSquare (masses X.mass) (labels X.start) (labels X.speed)
    rw [spin_cycle]
    exact h.spin
  · change (masses X.mass).energyOf (labels X.start) (labels X.speed)=_
    rw [Ejection.Cycle.energy]
    exact h.energy
  change Sweep.readings (Dates.rotate X).size t=_
  rw [Dates.same]
  exact h.record

lemma restore {k : Fin 3} (h : Realizes (system M k) i X) :
    ∃ Y : Trial t, Realizes M i Y := by
  fin_cases k
  · exact ⟨X,h⟩
  · exact ⟨_,h.rotate.rotate⟩
  exact ⟨_,h.rotate⟩

lemma launch {k : Fin 3} (u₀ : Units (system M k)) (b : Signs) (h : u₀.Ready ε T b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Trial t, Realizes M (u₀.datum ε T b) X := by
  filter_upwards [Resolution.at_scale h.valid (u₀.valid_scale ε T b)] with t ht
  obtain ⟨P,V,D,f,j⟩ := ht
  apply restore (X:=j.trial) (k:=k)
  refine ⟨rfl,⟨j.run.positive,j.hit,j.run.before⟩,j.global h.spin,?_,
    j.whole.signed.symm,funext j.whole.reads⟩
  rw [←j.whole.square,Lift.spin]
  exact mul_pos (pow_pos h.valid.size _) (sub_pos.mpr h.spin)

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
