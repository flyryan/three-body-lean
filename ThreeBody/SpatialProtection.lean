module

public import ThreeBody.SpatialEnvelope

/-! # A barrier for both time directions throughout a prescribed physical window -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

lemma both_sides (H : Run M e z) (hb : |clock M e z t| ≤ T)
    (hj : 0 < j) (he : j = spinFloor (z 0) x y) :
    envelope M e T j (z 0) ≤ height (z t) (clock M e z t) ∧
    envelope M e T j (z 0) ≤ barrier (pack (z t) (clock M e z t)) := by
  rcases le_total 0 t with ht|ht
  · have h := lower H ht ((le_abs_self _).trans hb) hj he
    have h₁ : envelope M e T j (z 0) ≤ bound M e T j (z 0) :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨h₁.trans h.1,h₁.trans h.2⟩
  have h₂ : clock M e (rewind z) (-t) ≤ T := by
    rw [clock_rewind,neg_neg]
    exact (neg_le_abs _).trans hb
  have h₃ : j = spinFloor (rewind z 0) x y := by rw [rewind,neg_zero,spin_rev,he]
  have h := lower H.past (neg_nonneg.mpr ht) h₂ hj h₃
  have h₁ : envelope M e T j (z 0) ≤ bound M e T j (rev (z 0)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  simp only [clock_rewind,rewind,neg_zero,neg_neg,pack_formula,height,sizeSq_rev,R_rev,neg_sq]
    at h
  rw [pack_formula]
  exact ⟨h₁.trans h.1,h₁.trans h.2⟩

/-- The lower bound can be fixed using the initial state and the physical deadline.
It applies to every sphere time whose physical reading lies within the window. -/
theorem protection (H : Run M e z) (hj : 0 < j) (he : j = spinFloor (z 0) x y) (T : ℝ) :
    let b := envelope M e T j (z 0)
    0 < b ∧ b ≤ 1 ∧ ∀ s : ℝ, |stamp (globe M e z s)| ≤ T →
      b ≤ (globe M e z s).2.2 ∧ b ≤ barrier (globe M e z s) := by
  refine ⟨envelope_pos H hj T,envelope_le _ _ _ _ _,fun s hs => ?_⟩
  rw [globe_time] at hs
  exact both_sides H hs hj he

end Horizon

end ThreeBody.Space
