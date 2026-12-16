module

public import ThreeBody.SpatialParitySeventh
public import ThreeBody.SpatialSymmetryQueriesMinimum

/-! # The six readings can hide time symmetry even with the masses known -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

open OddTest
variable {Z W : Trial t}

lemma Case.detect (h : Case M X) : Reflects X ↔
    Parameters.signal X 3=0 ∧ Parameters.signal X 13=0 ∧ Parameters.signal X 15=0 :=
  Mirror.iff_test X.valid X.inside h.eligible.2.2.2.1

theorem Quartet.symmetry (h : Quartet M X Y Z W) :
    Reflects X ∧ Reflects Y ∧ ¬Reflects Z ∧ ¬Reflects W := by
  have hr : Parameters.signal W 13= -(Parameters.signal Z 13) := by
    rw [h.test.reverse]; norm_num
  have hn := h.test.twist
  rw [h.a.detect,h.b.detect,h.c.detect,h.d.detect]
  exact ⟨⟨(h.test.flat 3 (by decide)).1,(h.test.flat 13 (by decide)).1,
    (h.test.flat 15 (by decide)).1⟩,⟨(h.test.flat 3 (by decide)).2,
    (h.test.flat 13 (by decide)).2,(h.test.flat 15 (by decide)).2⟩,
    fun he => hn (by linarith only [he.2.1,hr]),
    fun he => hn (by linarith only [he.2.1,hr])⟩

/-- For each mass list with at least two distinct masses, the six
prescribed answers allow both reversible and irreversible motions. -/
theorem mixed_symmetry (hm : ¬Sample.Equal M) (ht : 0<t) :
    ∃ X Y : Trial t, Case M X ∧ Case M Y ∧ fits empty X Y ∧ Reflects X ∧ ¬Reflects Y := by
  obtain ⟨X,Y,Z,W,h⟩ := four hm ht
  exact ⟨X,Z,h.a,h.c,h.rivals.2.2.2.1,h.symmetry.1,h.symmetry.2.2.1⟩

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
