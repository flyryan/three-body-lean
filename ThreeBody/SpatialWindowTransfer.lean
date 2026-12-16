module

public import ThreeBody.SpatialWindowCapture

/-! # When samples preserve every deterministic guarantee under bounded errors -/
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

variable {ι β : Type*} {full sample : Set ℝ} {signal : ι → ℝ → ℝ} {tol : ℝ → ℝ}

/-- Full data and sampled data are compared using the same pointwise
error allowances. The condition asks only about pairs of candidates. -/
def Enough (full sample : Set ℝ) (tol : ℝ → ℝ) (signal : ι → ℝ → ℝ) : Prop :=
  sample ⊆ full ∧ ∀ i j, (∀ t ∈ sample, |signal i t-signal j t| ≤ 2*tol t) →
    ∀ t ∈ full, |signal i t-signal j t| ≤ 2*tol t

/-- There is a common completion of every partial measurement for all
candidates compatible with that measurement. The predicted values at
unobserved times need not be unique. -/
theorem Enough.extend (h : Enough full sample tol signal) :
    ∃ complete : (ℝ → ℝ) → ℝ → ℝ,
      (∀ y, EqOn (complete y) y sample) ∧
      (∀ y i, Accepts sample tol (signal i) y ↔ Accepts full tol (signal i) (complete y)) ∧
      (∀ y z, EqOn y z sample → complete y=complete z) := by
  classical
  let lower (y : ℝ → ℝ) (u : ℝ) := {r : ℝ | ∃ i, Accepts sample tol (signal i) y ∧
    r=signal i u-tol u}
  let fill (y : ℝ → ℝ) (u : ℝ) := if u∈sample then y u else sSup (lower y u)
  have agrees (y) : EqOn (fill y) y sample := fun u hu => ite_eq_left hu
  refine ⟨fill,agrees,?_,?_⟩
  · intro y i
    constructor
    · intro hi u hu
      by_cases ha : u∈sample
      · rw [agrees y ha]
        exact hi u ha
      have hm : signal i u-tol u ∈ lower y u := ⟨i,hi,rfl⟩
      have hi' : ∀ z ∈ lower y u, z≤signal i u+tol u := by
        rintro _ ⟨j,hj,rfl⟩
        have hub := (abs_le.mp (h.2 j i (shared.mp ⟨y,hj,hi⟩) u hu)).2
        linarith
      have hl := le_csSup (show BddAbove (lower y u) from ⟨_,hi'⟩) hm
      have hr := csSup_le (show (lower y u).Nonempty from ⟨_,hm⟩) hi'
      rw [show fill y u=sSup (lower y u) by simp [fill,ha],abs_le]
      constructor <;> linarith
    intro hj u hu
    rw [←agrees y hu]
    exact hj u (h.1 hu)
  intro y z hz
  have he (i : ι) : Accepts sample tol (signal i) y ↔ Accepts sample tol (signal i) z := by
    unfold Accepts
    exact forall_congr' fun _ => forall_congr' fun hu => by rw [hz hu]
  funext u
  by_cases ha : u∈sample
  · rw [agrees y ha,agrees z ha,hz ha]
  have hm : lower y u=lower z u := by
    ext
    simp only [lower,mem_ofPred_eq,he]
  simp only [fill,ite_eq_right ha,hm]

/-- The desired output may be a classification, an estimate, a set of
possible outcomes or any other response constrained by the true state. -/
def Task (window : Set ℝ) (tol : ℝ → ℝ) (signal : ι → ℝ → ℝ) (ok : ι → β → Prop) : Prop :=
  ∃ rule : (ℝ → ℝ) → β, (∀ y z, EqOn y z window → rule y=rule z) ∧
    ∀ y i, Accepts window tol (signal i) y → ok i (rule y)

theorem Enough.same_tasks (h : Enough full sample tol signal) (ok : ι → β → Prop) :
    Task full tol signal ok ↔ Task sample tol signal ok := by
  constructor
  · obtain ⟨fill,_,ha,hb⟩ := h.extend
    rintro ⟨rule,_,hr⟩
    exact ⟨fun y => rule (fill y),fun _ _ hz => congrArg rule (hb _ _ hz),
      fun y i hi => hr _ i ((ha y i).mp hi)⟩
  rintro ⟨rule,eq,hr⟩
  exact ⟨rule,fun y z hz => eq y z (hz.mono h.1),fun y i hi => hr y i (fun u hu => hi u (h.1 hu))⟩

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
