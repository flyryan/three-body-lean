module

public import ThreeBody.SpatialWindowSharpPeak

/-! # A decision that needs both sides of the observation date -/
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

variable {p q z g : ℝ → ℝ} {δ : ℝ}

structure Split (p q z : ℝ → ℝ) (δ : ℝ) : Prop where
  pos : 0<δ
  right : Rises (fun s => q s-p s) δ
  left : Rises (fun s => z (-s)-p (-s)) δ

lemma Split.right_edge (h : Split p q z δ) :
    2*(4*δ) < |p δ-q δ| ∧ 2*(4*δ) < |q δ-z δ| := by
  have hv : 8*δ<q δ-p δ := h.right.far
  have hz := (h.left.left (-δ) ⟨le_rfl,neg_nonpos.mpr h.pos.le⟩).1
  rw [neg_neg] at hz
  rw [abs_sub_comm (p δ)]
  exact ⟨lt_of_lt_of_le (by linarith) (le_abs_self _),lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

lemma Split.left_edge (h : Split p q z δ) : 2*(4*δ) < |p (-δ)-z (-δ)| := by
  rw [abs_sub_comm]
  exact lt_of_lt_of_le (by linarith only [h.left.far]) (le_abs_self _)

/-- At accuracy 4δ the endpoints distinguish the three motions. -/
lemma Split.both (h : Split p q z δ) :
    Identify (Ends 0 δ) (fun _ => 4*δ) ![p,q,z] := by
  have hr : δ∈Ends 0 δ := Or.inl (zero_add δ).symm
  have hl : -δ∈Ends 0 δ := Or.inr (zero_sub δ).symm
  rw [identify_iff]
  intro i j hs
  by_contra hn
  have h₁ := hs _ hr
  have h₂ := hs _ hl
  obtain ⟨h₃,h₄⟩ := h.right_edge
  have h₅ := h.left_edge
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num at h₁ h₂
    first
    | exact h₃.not_ge h₁
    | exact h₄.not_ge h₁
    | exact h₅.not_ge h₂
    | rw [abs_sub_comm] at h₁ h₂
      first | exact h₃.not_ge h₁ | exact h₄.not_ge h₁ | exact h₅.not_ge h₂

/-- Every single date fails for that same accuracy, even if selected
with complete knowledge of the window, proposals and error bound. -/
lemma Split.no_date (h : Split p q z δ) (s : ℝ) (hs : s∈Dates 0 δ) :
    ¬Identify {s} (fun _ => 4*δ) ![p,q,z] := by
  rw [single_iff]
  intro ht
  have hh := (dates _ _).mp hs
  rcases le_total s 0 with he|he
  · have hi : 2*(4*δ) < |q s-p s| := ht 1 0 (by decide)
    have ho : |q s-p s| ≤ 8*δ := (h.right.left s ⟨hh.1,he⟩).2
    linarith
  have hi : 2*(4*δ) < |z s-p s| := ht 2 0 (by decide)
  have ho := (h.left.left (-s) ⟨neg_le_neg hh.2,neg_nonpos.mpr he⟩).2
  rw [neg_neg] at ho
  linarith

lemma Split.left_peak (h : Split p q z δ) : Peak (fun s => z s-p s) δ (-δ) := by
  refine ⟨(dates _ _).mpr ⟨le_rfl,by linarith [h.pos]⟩,?_⟩
  intro s hs hn
  have hi : -s ∈ Dates 0 δ := by simpa [Dates] using hs
  have he : -s ≠ δ := fun h => hn (by linarith)
  simpa using h.left.best.2 (-s) hi he

end Sharp
end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
