module

public import ThreeBody.SpatialAnalyticWindowIsolation
public import ThreeBody.SpatialRayShift

/-! # Changing the launch date within a collision-free window -/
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


namespace Window
open scoped ENNReal NNReal
open Parameters
variable {a₀ : Params} {U₀ : Set Params} {C₀ : ℝ} {ρ : ℝ≥0}

variable {X : Trial t}

/-- Rebase a global motion the specified number of time units before
the observed contact. Its mass list, energy, angular momentum and full
series there do not depend on where the ordinary initial data are taken. -/
theorem rebase (hl : X.life=univ) (hx : X.hit) (hs : 0<s)
    (ho : ∀ v ∈ Ico (t-s) t, Sundman.ordinary (X.path v)) :
    ∃ Y : Trial s, Y.mass=X.mass ∧ Y.life=univ ∧ Y.hit ∧
      Y.energy=X.energy ∧ Y.spin=X.spin ∧
      total Y.mass Y.start Y.speed=total X.mass X.start X.speed ∧
      (∀ v ∈ Ico 0 s, Sundman.ordinary (Y.path v)) ∧ Parameters.signal Y=Parameters.signal X := by
  have allmem (u : ℝ) : u∈X.life := by rw [hl]; exact mem_univ _
  have h₀ := ho (t-s) ⟨le_rfl,sub_lt_self _ hs⟩
  obtain ⟨D,g,H,he,_,_,hf⟩ := Fork.date X.valid.flight (allmem (t-s)) h₀
  have hall (u : ℝ) := hf u (allmem _)
  have hg (v : ℝ) : g v=X.path (v+(t-s)) := (hall v).2
  have hspin : total X.mass (X.path (t-s)) (deriv X.path (t-s))=
      total X.mass X.start X.speed := by
    have hv := spin_invariant X.valid.flight X.valid.flight.origin (allmem (t-s))
      (regular_start X.valid) h₀
    rwa [X.valid.position,X.valid.velocity.deriv] at hv
  let Y : Trial s := ⟨X.mass,_,_,D,g,H,(hall s).1⟩
  refine ⟨Y,rfl,eq_univ_of_forall fun u => (hall u).1,?_,he,?_,hspin,?_,?_⟩
  · change ¬Sundman.ordinary (g s)
    rwa [hg,show s+(t-s)=t by ring]
  · exact congrArg (fun x : E => ‖x‖^2) hspin
  · rintro v ⟨ha,hb⟩
    change Sundman.ordinary (g v)
    rw [hg]
    exact ho _ ⟨by linarith,by linarith⟩
  have heq : chart Y.size s = chart X.size t := by
    funext u
    change X.mass.spread (g (s+u^3)) = X.mass.spread (X.path (t+u^3))
    rw [hg,show s+u^3+(t-s)=t+u^3 by ring]
  exact congrArg term heq

end Window
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
