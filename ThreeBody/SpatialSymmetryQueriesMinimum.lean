module

public import ThreeBody.SpatialSymmetryQueriesPair

/-! # Three coefficient queries are necessary for reversal symmetry, at arbitrary orders -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

open MeasurementDimension

/-- Even the second order can be an arbitrary function of the first response.
The two orbits may have different masses, both have the prescribed value of G. -/
theorem indistinguishable (hg : 0<G) (hs : 0<s) (policy : List ℝ → ℕ) :
    ∃ X Y : Trial s, At G X ∧ At G Y ∧ ¬Reflects X ∧ Reflects Y ∧
      ∀ m : ℕ, m<3 →
        Parameters.result (Parameters.query policy) (Parameters.signal X) m =
          Parameters.result (Parameters.query policy) (Parameters.signal Y) m := by
  obtain ⟨X,Y,hX,hY,hx,hy,h₁,ha,hb⟩ :=
    obstruction hg hs (policy []) (policy [target (policy [])])
  refine ⟨X,Y,hX,hY,ha,hb,?_⟩
  intro m hm
  interval_cases m <;> simp [Parameters.result,Parameters.query,answers,hx,hy,h₁]

/-- Sharp worst-case cost when the pair, gravity, first collision date,
global existence and nonzero spin are known but the masses are unknown. -/
theorem minimum (hg : 0<G) (hs : 0<s) :
    IsLeast {m : ℕ | ∃ policy, Decides G s policy m} 3 := by
  refine ⟨⟨OddTest.three,OddTest.test _ _⟩,?_⟩
  rintro m ⟨policy,hd⟩
  by_contra! hm
  obtain ⟨X,Y,hX,hY,ha,hb,he⟩ := indistinguishable hg hs policy
  exact ha ((hd X Y hX hY (he m hm)).mpr hb)

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
