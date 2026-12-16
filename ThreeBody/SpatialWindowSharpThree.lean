module

public import ThreeBody.SpatialWindowSharpTwo

/-! # Three dates are necessary if the accuracy is not fixed -/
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

variable {u v w y : Trial 0}

def needed (δ : ℝ) : Set ℝ := {-δ,0,δ}

lemma continuous {δ : ℝ}
    (h : ∀ i, ∀ s ∈ Dates 0 δ, s∈(all_four u v w y i).life ∧
      Sundman.ordinary ((all_four u v w y i).path s)) (i : Fin 4) :
    ContinuousOn (all_four u v w y i).size (Dates 0 δ) := fun s hs =>
  (dilated (all_four u v w y i).valid.flight (h i s hs).1).1.continuousAt.continuousWithinAt

lemma force_three {δ : ℝ} (h : Four u v w y)
    (ha : ∀ i, ∀ s ∈ Dates 0 δ, s∈(all_four u v w y i).life ∧
      Sundman.ordinary ((all_four u v w y i).path s))
    (sp : Split u.size v.size w.size δ) (pe : Peak (fun s => y.size s-u.size s) δ 0)
    {s : Set ℝ} (hs : IsCompact s) (ht : ∀ ε : ℝ, 0≤ε →
      Enough (Dates 0 δ) s (fun _ => ε) (fun i => (all_four u v w y i).size)) :
    needed δ ⊆ s := by
  have h₁ := required hs (continuous ha) ht (i:=1) (j:=0) sp.right.best
    (abs_pos.mpr (sub_ne_zero.mpr (by
      change v.size δ ≠ u.size δ
      have hf : 8*δ < v.size δ-u.size δ := sp.right.far
      linarith [sp.pos])))
  have h₂ := required hs (continuous ha) ht (i:=2) (j:=0) sp.left_peak
    (abs_pos.mpr (sub_ne_zero.mpr (by
      change w.size (-δ) ≠ u.size (-δ)
      have hf : 8*δ < w.size (-δ)-u.size (-δ) := sp.left.far
      linarith [sp.pos])))
  have h₀ := required hs (continuous ha) ht (i:=3) (j:=0) pe
    (abs_pos.mpr (sub_ne_zero.mpr (by
      change y.size 0 ≠ u.size 0
      rw [h.rest.curve.start,h.reference.curve.start];norm_num)))
  exact insert_subset h₂ (insert_subset h₀ (singleton_subset_iff.mpr h₁))

/-- Every fixed compact set of observation dates that preserves all
yes/no decisions for all error levels contains both endpoints and the
center. Those three dates suffice. This applies in particular to every
finite sampling schedule. -/
theorem three_needed :
    ∃ u v w y, Four u v w y ∧
    let xs := all_four u v w y
    let p := fun i => (xs i).size
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ i, ∀ s ∈ Dates 0 δ, s∈(xs i).life ∧ Sundman.ordinary ((xs i).path s)) ∧
      ∀ s ⊆ Dates 0 δ, IsCompact s →
        ((∀ ε : ℝ, 0≤ε → ∀ ok : Fin 4 → Bool → Prop,
          Task (Dates 0 δ) (fun _ => ε) p ok → Task s (fun _ => ε) p ok) ↔
        needed δ ⊆ s) := by
  obtain ⟨u,v,w,y,h⟩ := exists_four
  refine ⟨u,v,w,y,h,?_⟩
  let xs := all_four u v w y
  filter_upwards [actual xs,h.split,finite_list xs] with δ ha ⟨sp,pe⟩ hb
  refine ⟨ha,?_⟩
  intro s hs hk
  simp only [← all_tasks hs]
  refine ⟨force_three h ha sp pe hk,?_⟩
  intro hsub ε _
  refine ⟨hs,?_⟩
  intro i j hj
  apply (hb.2 ε).2 i j
  intro r hr
  apply hj r
  apply hsub
  rcases hr with hr|hr|⟨hr,_⟩ <;> simp [needed,hr]

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
