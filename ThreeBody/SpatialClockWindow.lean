module

public import ThreeBody.SpatialHours

/-! # Reaching a time using only the intervening clock readings -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

/-- A lower bound on both denominators, required only at readings
between zero and the requested time, in either order. -/
def Corridor (M : Masses) (e : ℝ) (z : ℝ → Phase) (T b : ℝ) :=
  ∀ s, stamp (globe M e z s) ∈ Icc (min 0 T) (max 0 T) →
    b ≤ (globe M e z s).2.2 ∧ b ≤ barrier (globe M e z s)

lemma reading_cont (H : Run M e z) : Continuous (fun s => stamp (globe M e z s)) := by
  have ha : Continuous (access M e z) := continuous_iff_continuousAt.mpr
    (fun s => (H.access_deriv s).continuousAt)
  simp only [globe_time]
  exact H.clock_cont.comp ha

/-- A clock that stays protected up to the target cannot stop short of it. -/
theorem corridor_reaches (H : Run M e z) (hb : 0 < b) (hw : Corridor M e z T b) :
    Controlled M e z T b (reach M e |T| b) := by
  let f := fun s => stamp (globe M e z s)
  have h₀ : f 0 = 0 := read_zero H
  have hm : Monotone f := H.globe_strict.monotone
  have hc : Continuous f := reading_cont H
  let L := reach M e |T| b
  have hL : 0 < L := lt_of_lt_of_le (Meter.radius_pos M e hb) (le_max_left _ _)
  have ha : ∀ s, f s ∈ Icc (min 0 T) (max 0 T) → |s| ≤ L := by
    intro s hs
    rcases le_total 0 s with ht|ht
    · rw [abs_of_nonneg ht]
      apply Meter.span_le H hb (s := 0)
      · rw [zero_add]
        intro u hu
        exact (hw u ⟨(min_le_left _ _).trans (h₀.ge.trans (hm hu.1)),
          (hm hu.2).trans hs.2⟩).2
      rw [zero_add,read_zero H,sub_zero]
      exact hs.2.trans (max_le (abs_nonneg _) (le_abs_self _))
    rw [abs_of_nonpos ht]
    apply Meter.span_le H hb (s := s)
    · rw [add_neg_cancel]
      intro u hu
      exact (hw u ⟨hs.1.trans (hm hu.1),(hm hu.2).trans (h₀.le.trans (le_max_left _ _))⟩).2
    rw [add_neg_cancel,read_zero H,zero_sub]
    exact neg_le.mpr ((le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le _)).trans hs.1)
  let D := L + 1
  have hD : 0 < D := by unfold D; positivity
  have h₁ : f (-D) ≤ T := by
    by_contra! h
    have h' := ha (-D) ⟨(min_le_right _ _).trans h.le, (hm (neg_nonpos.mpr hD.le)).trans
      (h₀.le.trans (le_max_left _ _))⟩
    rw [abs_neg,abs_of_pos hD] at h'
    exact (lt_add_one L).not_ge h'
  have h₂ : T ≤ f D := by
    by_contra! h
    have h' := ha D ⟨(min_le_left _ _).trans (h₀.ge.trans (hm hD.le)),
      h.le.trans (le_max_right _ _)⟩
    rw [abs_of_pos hD] at h'
    exact (lt_add_one L).not_ge h'
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (neg_le_self hD.le) hc.continuousOn
    (show T ∈ Icc (f (-D)) (f D) from ⟨h₁,h₂⟩)
  have hi : f s ∈ Icc (min 0 T) (max 0 T) := by
    rw [hs]
    exact ⟨min_le_right _ _,le_max_right _ _⟩
  exact ⟨hb,s,hs,ha s hi,hw s hi⟩

end Horizon

end ThreeBody.Space
