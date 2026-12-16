module

public import ThreeBody.SpatialWindowSharpSplit

/-! # When an observation date is indispensable -/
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
namespace Sharp

variable {ι : Type*} {p : ι → ℝ → ℝ} {s : Set ℝ} {δ : ℝ} {i j : ι}

/-- If a continuous pair has a unique largest gap, any compact set of
sample dates that works for all accuracies has to include its location. -/
lemma required (h : IsCompact s) (hc : ∀ i, ContinuousOn (p i) (Dates 0 δ))
    (he : ∀ ε : ℝ, 0≤ε → Enough (Dates 0 δ) s (fun _ => ε) p)
    (hp : Peak (fun u => p i u-p j u) δ t) (hn : 0 < |p i t-p j t|) :
    t∈s := by
  have h₀ := he 0 le_rfl
  by_contra ht
  by_cases hs : s.Nonempty
  · obtain ⟨u,hu,hm⟩ := h.exists_isMaxOn hs (((hc i).sub (hc j)).abs.mono h₀.1)
    have hh := he (|p i u-p j u|/2) (by positivity)
    have hg := hp.2 u (h₀.1 hu) (fun e => ht (e ▸ hu))
    have hx := hh.2 i j (fun v hv => by rw [mul_div_cancel₀ _ two_ne_zero]; exact hm hv)
      t hp.1
    linarith
  have hh := h₀.2 i j (fun v hv => (hs ⟨v,hv⟩).elim) t hp.1
  linarith

/-- A pair that is separated by the full observation but still compatible
at the sampled dates gives a yes/no task that cannot be preserved. The
other candidates may be assigned either answer. -/
theorem all_tasks {full : Set ℝ} {tol : ℝ → ℝ} (hs : s ⊆ full) :
    Enough full s tol p ↔
    ∀ ok : ι → Bool → Prop, Task full tol p ok → Task s tol p ok := by
  refine ⟨fun h ok => (h.same_tasks ok).mp,fun h => ⟨hs,?_⟩⟩
  intro i j hij t ht
  by_contra! hgap
  let ok (k : ι) (b : Bool) := (k=i → b=true) ∧ (k=j → b=false)
  have ht' : Task full tol p ok := by
    refine ⟨fun y => decide (|y t-p i t| ≤ tol t),?_,?_⟩
    · intro y z he
      simp only [he ht]
    intro y k hk
    constructor
    · rintro rfl
      exact decide_eq_true (hk t ht)
    rintro rfl
    apply decide_eq_false
    intro hi
    have h₁ := abs_le.mp hi
    have h₂ := abs_le.mp (hk t ht)
    rcases lt_abs.mp hgap with he|he <;> linarith
  obtain ⟨rule,_,good⟩ := h ok ht'
  obtain ⟨y,hi,hj⟩ := shared.mpr hij
  exact Bool.noConfusion (((good y i hi).1 rfl).symm.trans ((good y j hj).2 rfl))

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
