module

public import ThreeBody.SpatialWindowList

/-! # A single date for two candidates and at most three for a finite list -/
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

variable {ι β : Type*}

/-- A common short window works at every accuracy and for every task on
a finite set of proposed motions. Individual readings may have arbitrary
errors meeting the stated pointwise bound. -/
theorem list_decision [Finite ι] (xs : ι → Trial t) :
    let p := fun i => (xs i).size
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ s ∈ Dates t δ, ∀ i, s ∈ (xs i).life) ∧
      ∀ ε : ℝ, ∀ ok : ι → β → Prop,
        Task (Dates t δ) (fun _ => ε) p ok ↔
        Task (Samples p t δ) (fun _ => ε) p ok := by
  filter_upwards [finite_list xs] with δ hδ
  exact ⟨hδ.1, fun ε ok => (hδ.2 ε).same_tasks ok⟩

/-- With just two candidates, the choice can be made once, independently
of the window size, error bound and the question to be answered. -/
theorem one_date (xs : Bool → Trial t) :
    let p := fun i => (xs i).size
    ∃ r : ℝ, (Side r ∨ r=0) ∧ (p true t=p false t → Side r) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ),
        (∀ s ∈ Dates t δ, ∀ i, s ∈ (xs i).life) ∧
        ∀ ε : ℝ, ∀ ok : Bool → β → Prop,
          Task (Dates t δ) (fun _ => ε) p ok ↔
          Task {t+r*δ} (fun _ => ε) p ok := by
  let p := fun i => (xs i).size
  have ha : ∀ i, AnalyticAt ℝ (chart (p i) t) 0 :=
    fun i => analytic_chart (xs i).valid (regular_launch (xs i).valid) (xs i).inside
  obtain ⟨r,hr,hc,hw⟩ := capture (ha true) (ha false)
  refine ⟨r,hr,hc,?_⟩
  filter_upwards [finite_list xs,hw,self_mem_nhdsWithin] with δ hδ hmax hd
  refine ⟨hδ.1,?_⟩
  intro ε ok
  suffices he : Enough (Dates t δ) {t+r*δ} (fun _ => ε) p from he.same_tasks ok
  refine ⟨singleton_subset_iff.mpr (endpoint_mem (le_of_lt hd) hr),?_⟩
  intro i j h s hs
  have hy := h _ (mem_singleton (t+r*δ))
  refine LE.le.trans ?_ hy
  cases i <;> cases j
  · simp
  · simpa only [abs_sub_comm] using hmax s hs
  · exact hmax s hs
  · simp

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
