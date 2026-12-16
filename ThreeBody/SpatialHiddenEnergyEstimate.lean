module

public import ThreeBody.SpatialAllRowsLeast

/-! # Optimal worst-case estimation and exact decisions on arbitrary sets of observations -/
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

variable {ι : Type*} {window : Set ℝ} {tol p₁ p₂ y : ℝ → ℝ}
  {signal : ι → ℝ → ℝ} {target : ι → ℝ} {ε : ℝ}

/-- Each observation may have its own absolute error allowance. -/
def Accepts (window : Set ℝ) (tol p y : ℝ → ℝ) : Prop :=
  ∀ t ∈ window, |y t-p t| ≤ tol t

theorem shared :
    (∃ y, Accepts window tol p₁ y ∧ Accepts window tol p₂ y) ↔
      ∀ t ∈ window, |p₁ t-p₂ t| ≤ 2*tol t := by
  constructor
  · rintro ⟨w,ha,hb⟩ t ht
    have h₁ := abs_le.mp (ha t ht)
    have h₂ := abs_le.mp (hb t ht)
    rw [abs_le]
    constructor <;> linarith
  intro h
  refine ⟨fun t => (p₁ t+p₂ t)/2,?_,?_⟩
  all_goals
    intro t ht
    have hh := abs_le.mp (h t ht)
    rw [abs_le]
    constructor <;> linarith

/-- A deterministic estimate with error at most ε for every candidate
and every way of measuring it within the allowed errors. -/
def Guarantee (window : Set ℝ) (tol : ℝ → ℝ) (signal : ι → ℝ → ℝ)
    (target : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ estimate : (ℝ → ℝ) → ℝ, ∀ y i,
    Accepts window tol (signal i) y → |estimate y-target i| ≤ ε

/-- An exact pairwise criterion for arbitrary families, with no topology
on the parameter set. It covers irregular sampling and continuous windows.
The upper bound is existential and need not be computable. -/
theorem minimax :
    Guarantee window tol signal target ε ↔
      ∀ i j, (∀ t ∈ window, |signal i t-signal j t| ≤ 2*tol t) →
        |target i-target j| ≤ 2*ε := by
  constructor
  · rintro ⟨estimate,he⟩ i j h
    obtain ⟨w,hi,hj⟩ := shared.mpr h
    have h₁ := abs_le.mp (he w i hi)
    have h₂ := abs_le.mp (he w j hj)
    rw [abs_le]
    constructor <;> linarith
  intro h
  let lower := fun y => {z : ℝ | ∃ i, Accepts window tol (signal i) y ∧ z=target i-ε}
  refine ⟨fun y => sSup (lower y),fun w i hi => ?_⟩
  have hmem : target i-ε ∈ lower w := ⟨i,hi,rfl⟩
  have up : ∀ z ∈ lower w, z≤target i+ε := by
    rintro _ ⟨j,hj,rfl⟩
    have hu := (abs_le.mp (h j i (shared.mp ⟨w,hj,hi⟩))).2
    linarith
  have h₁ := le_csSup (show BddAbove (lower w) from ⟨_,up⟩) hmem
  have h₂ := csSup_le (show (lower w).Nonempty from ⟨_,hmem⟩) up
  rw [abs_le]
  constructor <;> linarith

/-- Deciding a property exactly requires one separating observation for
each pair on opposite sides. The separating time may vary with the pair. -/
theorem decide_iff (window : Set ℝ) (tol : ℝ → ℝ) (signal : ι → ℝ → ℝ) (yes : ι → Prop) :
    (∃ decide : (ℝ → ℝ) → Prop, ∀ y i,
      Accepts window tol (signal i) y → (decide y ↔ yes i)) ↔
      ∀ i j, yes i → ¬ yes j → ∃ t ∈ window, 2*tol t < |signal i t-signal j t| := by
  constructor
  · rintro ⟨test,ht⟩ i j hi hj
    by_contra! h
    obtain ⟨w,hu,hv⟩ := shared.mpr h
    exact hj ((ht w j hv).mp ((ht w i hu).mpr hi))
  intro h
  refine ⟨fun w => ∃ j, Accepts window tol (signal j) w ∧ yes j,?_⟩
  intro w i hi
  refine ⟨?_,fun h₀ => ⟨i,hi,h₀⟩⟩
  rintro ⟨j,hj,h₁⟩
  by_contra h₂
  obtain ⟨t,ht,hg⟩ := h j i h₁ h₂
  exact (not_lt.mpr (shared.mp ⟨w,hj,hi⟩ t ht)) hg

end Measurement

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
