module

public import ThreeBody.SpatialOddTestPair

/-! # The minimum number of odd orders needed to recognize time symmetry -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


open MeasurementDimension
variable {m : ℕ}

/-- The order selected next can be any function of the previous answers.
The date of the first collision, the pair and G are fixed in advance. -/
def Decides (G s : ℝ) (policy : List ℝ → ℕ) (m : ℕ) : Prop :=
  ∀ X Y : Trial s, At G X → At G Y →
    Parameters.result (Parameters.query policy) (Parameters.signal X) m =
      Parameters.result (Parameters.query policy) (Parameters.signal Y) m →
    (Reflects X ↔ Reflects Y)

def three (past : List ℝ) : ℕ :=
  if past.length=0 then 3 else if past.length=1 then 13 else 15

lemma test (G s : ℝ) : Decides G s three 3 := by
  intro X Y hx hy he
  simp [Parameters.result,Parameters.query,answers,three] at he
  have hi : Reflects X ↔ (Parameters.signal X 3=0 ∧ Parameters.signal X 13=0 ∧
      Parameters.signal X 15=0) := Mirror.iff_test X.valid X.inside hx.1.2.2.2.1
  have hj : Reflects Y ↔ (Parameters.signal Y 3=0 ∧ Parameters.signal Y 13=0 ∧
      Parameters.signal Y 15=0) := Mirror.iff_test Y.valid Y.inside hy.1.2.2.2.1
  rw [hi,hj,he.1,he.2.1,he.2.2]

def OddPolicy (policy : List ℝ → ℕ) : Prop := ∀ past,policy past%2=1

theorem least (hG : 0<G) (hs : 0<s) :
    IsLeast {m : ℕ | ∃ policy, OddPolicy policy ∧ Decides G s policy m} 3 := by
  refine ⟨⟨three,?_,test _ _⟩,?_⟩
  · intro past
    unfold three
    split_ifs <;> decide
  rintro m ⟨policy,ho,hd⟩
  by_contra! hm
  obtain ⟨X,Y,j⟩ := rivals hG hs (ho []) (ho [0])
  apply j.different
  refine (hd X Y j.first j.second ?_).mpr j.symmetric
  have ha := j.all _ (ho [])
  have hb := j.all _ (ho [0])
  interval_cases m <;> simp [Parameters.result,Parameters.query,answers,
    j.zero₁,j.zero₂,ha,hb]

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
