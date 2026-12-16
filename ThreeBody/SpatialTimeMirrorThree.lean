module

public import ThreeBody.SpatialTimeMirrorRead

/-! # Three scalar readings test the odd coefficients through order sixteen -/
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


namespace Mirror
open Resolution

/-- The cubic, thirteenth and fifteenth coefficients in cube-root time. -/
def Test (p : ℝ → ℝ) (s : ℝ) : Prop :=
  term (chart p s) 3=0 ∧ term (chart p s) 13=0 ∧ term (chart p s) 15=0

lemma all_three (hi : Reads M R ℓ e p s i) (ht : Test p s) :
    ∀ k≤16, k%2=1 → term (chart p s) k=0 := by
  obtain ⟨a,b,c⟩ := ht
  have h₉ : term (chart p s) 9=0 := by
    rw [hi.exact_row _ (by decide)] at a ⊢
    change 2*i.I*i.p=0 at a
    change -i.I*i.g*i.p/3=0
    linear_combination -i.g/6*a
  intro k hk ho
  have : k=1 ∨ k=3 ∨ k=5 ∨ k=7 ∨ k=9 ∨ k=11 ∨ k=13 ∨ k=15 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hi.exact_row _ (by decide)
  · exact a
  · exact hi.exact_row _ (by decide)
  · exact hi.exact_row _ (by decide)
  · exact h₉
  · exact hi.exact_row _ (by decide)
  · exact b
  exact c

lemma paired (H : MaximalFlight M Q V D f) (hs : s∈D) (hc : lengthAt f s=0)
    (ht : Test (inertiaAt M f) s) :
    ∀ k≤16, k%2=1 → term (chart (inertiaAt M f) s) k=0 := by
  obtain ⟨_,hL,cL⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  obtain ⟨_,hi⟩ := available H hs hc hL cL
  exact all_three hi ht

lemma odd_rows (H : MaximalFlight M Q V D f) (hs : s∈D)
    (hc : ¬Sundman.ordinary (f s)) (ht : Test (inertiaAt M f) s) :
    ∀ k≤16, k%2=1 → term (chart (inertiaAt M f) s) k=0 := by
  have he (N : Masses) (g : ℝ → Triple3) :
      inertiaAt (masses N) (Ejection.Cycle.next g)=inertiaAt N g :=
    funext fun _ => Ejection.Cycle.spread _ _
  rcases (labels_split f s).mp hc with h|h|h
  · exact paired H hs h ht
  · rw [←he M f] at ht ⊢
    exact paired (cycle_maximal H) hs h ht
  rw [←he M f,←he (masses M) (Ejection.Cycle.next f)] at ht ⊢
  exact paired (cycle_maximal (cycle_maximal H)) hs h ht

end Mirror
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
