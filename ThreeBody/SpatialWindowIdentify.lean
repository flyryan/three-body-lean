module

public import ThreeBody.SpatialWindowSymmetry

/-! # The exact threshold for identifying a candidate -/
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


namespace Measurement

variable {ι : Type*} {signal : ι → ℝ → ℝ} {window : Set ℝ} {tol : ℝ → ℝ}

/-- One of the candidates must be named, correctly for every admissible
measurement. A response is also defined on inconsistent data. -/
def Identify (window : Set ℝ) (tol : ℝ → ℝ) (signal : ι → ℝ → ℝ) :=
  Task window tol signal (@Eq ι)

/-- Pairwise strict separation is necessary and sufficient for exact
identification. This includes equality at the boundary of two closed
error intervals. -/
theorem identify_iff [Nonempty ι] :
    Identify window tol signal ↔
    ∀ i j, (∀ s ∈ window, |signal i s-signal j s| ≤ 2*tol s) → i=j := by
  classical
  constructor
  · rintro ⟨rule,_,hr⟩ i j h
    obtain ⟨z,hi,hj⟩ := shared.mpr h
    exact (hr _ _ hi).trans (hr _ _ hj).symm
  intro h
  let select (S : Set ι) := if hs : S.Nonempty then hs.choose else Classical.arbitrary ι
  let fits (y : ℝ → ℝ) := {i | Accepts window tol (signal i) y}
  refine ⟨fun y => select (fits y),?_,?_⟩
  · intro y z hz
    apply congrArg select
    ext i
    simp only [fits,mem_ofPred_eq,Accepts]
    exact forall_congr' fun _ => forall_congr' fun hs => by rw [hz hs]
  intro y i hi
  have hs : (fits y).Nonempty := ⟨i,hi⟩
  have hm : select (fits y) ∈ fits y := by
    simp only [select,dite_eq_left hs]
    exact hs.choose_spec
  exact h _ _ (shared.mp ⟨y,hi,hm⟩)

theorem single_iff [Nonempty ι] (b : ℝ) :
    Identify {t} (fun _ => b) signal ↔
      ∀ i j, i≠j → 2*b < |signal i t-signal j t| := by
  rw [identify_iff]
  constructor
  · intro h i j hn
    by_contra! ht
    exact hn (h i j (by simpa using ht))
  intro h i j ht
  by_contra hn
  exact (h i j hn).not_ge (ht t (mem_singleton t))

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
