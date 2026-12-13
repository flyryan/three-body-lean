module

public import ThreeBody.SpaceSharedHeight

/-! # One-sided comparisons that cannot skip the true interval at a contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

/-- Increase the search coordinate in either direction from time zero. -/
def along (back : Bool) (s : ℝ) := if back then -s else s

/-- This asks only whether the whole allowed error interval is before T
in the chosen direction. It never reports true on the far side of T. -/
def prior (back : Bool) (T d : ℝ) (A : Sphere) : Bool :=
  decide (along back (timeResidual T A) + (1+|T|)*d < 0)

lemma prior_false (hB : 0 < B.2.2) (ha : ‖B - A‖ ≤ d)
    (ht : along back T ≤ along back (stamp B)) : prior back T d A = false := by
  apply decide_eq_false
  have he := residual_eq T hB
  have ha' := abs_le.mp (residual_bound T ha)
  cases back <;> simp only [along,Bool.false_eq_true,ite_eq_left,ite_eq_right,not_false_eq_true,
    neg_le_neg_iff] at ht ⊢
  · linarith only [ha'.2,he,mul_nonneg hB.le (sub_nonneg.mpr ht)]
  linarith only [ha'.1,he,mul_nonpos_of_nonneg_of_nonpos hB.le (sub_nonpos.mpr ht)]

lemma prior_true (H : Margins M e T ε b h d)
    (hB : b/2 ≤ B.2.2) (ha : ‖B - A‖ ≤ d)
    (ht : clockGap M e b h ≤ along back T - along back (stamp B)) :
    prior back T d A = true := by
  apply decide_eq_true
  have hp := div_pos H.pos two_pos
  have hx := mul_le_mul hB ht (gap_pos M e H.pos H.mesh).le (hp.le.trans hB)
  have he := residual_eq T (hp.trans_le hB)
  have ha' := abs_le.mp (residual_bound T ha)
  cases back <;> simp only [along,Bool.false_eq_true,ite_eq_left,ite_eq_right,not_false_eq_true]
    at hx ⊢ <;> linarith only [ha'.1,ha'.2,he,hx,H.slack]

lemma clock_order (H : Run M e z) (ht : stamp (globe M e z s) = T)
    (hu : along back s ≤ along back t) :
    along back T ≤ along back (stamp (globe M e z t)) := by
  rw [←ht]
  cases back
  · exact H.globe_strict.monotone hu
  exact neg_le_neg (H.globe_strict.monotone (le_of_neg_le_neg hu))

lemma clock_lead (H : Run M e z) (hb : 0 < b) (hh : 0 < h)
    (hs : b ≤ barrier (globe M e z s)) (ht : stamp (globe M e z s) = T)
    (hu : width M e / 2 * h ≤ along back s - along back t) :
    clockGap M e b h ≤ along back T - along back (stamp (globe M e z t)) := by
  obtain ⟨hf,hp⟩ := Meter.two_sided H hb hs (stepSpan_pos M e hb hh) (min_le_right _ _)
  rw [ht] at hf hp
  have h₀ : stepSpan M e b h ≤ along back s - along back t := (min_le_left _ _).trans hu
  cases back
  · change stepSpan M e b h ≤ s-t at h₀
    exact hp.trans (sub_le_sub le_rfl (H.globe_strict.monotone (by linarith only [h₀])))
  change stepSpan M e b h ≤ -s - -t at h₀
  change clockGap M e b h ≤ -T - -stamp (globe M e z t)
  rw [neg_sub_neg]
  exact hf.trans (sub_le_sub (H.globe_strict.monotone (by linarith only [h₀])) le_rfl)

end Shared
end Horizon

end ThreeBody.Space
