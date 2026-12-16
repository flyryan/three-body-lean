module

public import ThreeBody.SpatialSampleSharp

/-! # All five precision thresholds occur, with any gravity and any positive wait -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Resolution (Suffices)

lemma by_example (hg : 0<G) (ht : 0<t) (hk : n=18 ∨ n=19 ∨ n=20) :
    ∃ M : Masses, M.G=G ∧ Sharp M t n := by
  obtain ⟨M,hM,h⟩ := (Resolution.all_cutoffs G hg n).mpr (.inr hk)
  exact ⟨M,hM,high ht (by omega) h⟩

theorem three_four_five (hg : 0<G) (ht : 0<t) :
    Sharp ⟨3,4,5,G,by norm_num,by norm_num,by norm_num,hg⟩ t 15 := by
  apply fifth (by norm_num [Equal]) ht
  refine (Resolution.sixteen_iff ?_).mpr le_rfl
  apply Resolution.range_of_bounds <;> norm_num

theorem unbalanced (hg : 0<G) (ht : 0<t) :
    Sharp ⟨7000,41,59,G,by norm_num,by norm_num,by norm_num,hg⟩ t 18 :=
  high ht (by decide) (Resolution.cutoff_eighteen _ hg)

/-- For an ordinary size measurement appended to rows 0, 3, 6, 8,
10 and 16, these are exactly the five possible sharp exponents multiplied
by three. A rival pair can always be taken with a prescribed waiting time
before first impact. -/
theorem all_five (hg : 0<G) (ht : 0<t) (n : ℕ) :
    (∃ M : Masses, M.G=G ∧ Sharp M t n) ↔ n=13 ∨ n=15 ∨ n=18 ∨ n=19 ∨ n=20 := by
  constructor
  · rintro ⟨M,_,h⟩
    rcases list M ht with h'|h'|h'|h'|h' <;> have := h.unique h' <;> omega
  rintro (rfl|rfl|h)
  · exact ⟨⟨1,1,1,G,one_pos,one_pos,one_pos,hg⟩,rfl,thirds ⟨rfl,rfl⟩ ht⟩
  · exact ⟨_,rfl,three_four_five hg ht⟩
  exact by_example hg ht h

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
