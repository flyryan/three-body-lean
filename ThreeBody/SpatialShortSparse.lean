module

public import ThreeBody.SpatialShortEndpoints

/-! # Eight exact readings suffice for a finite list of conserved quantities -/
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

open Measurement
namespace Resolve

/-- The coefficients used to bound energy and angular momentum.
Neither the other coefficients nor the date are needed. -/
def eight : Finset ℕ := {0,3,4,6,8,10,12,14}

/-- All physical values of this pair of conserved quantities may be
compared even when different proposals have different collision times. -/
def PossiblePair (J : Coeff) (z : ℝ × ℝ) :=
  ∃ (t : ℝ) (X : Trial t), X.hit ∧
    (∀ k∈eight, Sweep.readings X.size t k=J k) ∧ (X.energy,X.spin)=z

theorem eight_bound (J : Coeff) : Turning.Limits (PossiblePair J) 120 := by
  refine (Counts.list (J:=J)).fold le_rfl (Counts.conservation J) ?_
  rintro _ ⟨t,X,hX,h,rfl⟩
  obtain ⟨v⟩ := X.view hX
  obtain ⟨i,hi⟩ := describe v
  have hu (k : ℕ) (hk : k∈eight) : J k=i.coefficient k := by
    have hmm : k≤20 := by
      simp only [eight,Finset.mem_insert,Finset.mem_singleton] at hk
      omega
    exact (h k hk).symm.trans (hi.reads _ hmm)
  have hh : Counts.Reads J i :=
    ⟨hi.possible, hu 0 (by decide +kernel), hu 3 (by decide +kernel),
      hu 4 (by decide +kernel), hu 6 (by decide +kernel), hu 8 (by decide +kernel),
      hu 10 (by decide +kernel), hu 12 (by decide +kernel), hu 14 (by decide +kernel)⟩
  exact ⟨_,⟨i,hh,rfl⟩,by rw [hh.conservation,hi.signed,hi.square]⟩

end Resolve
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
