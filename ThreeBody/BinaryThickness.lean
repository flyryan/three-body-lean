module

public import ThreeBody.BinaryImpulse

/-! # A strictly positive lower bound on the starting area for bounded binary targets away from the origin -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Binary
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r u h d a b c k p l : ℝ} {q v : ℝ → Bodies E} {M : Masses} {Q V : Bodies E}

namespace Band
variable (D : Band)

def high := factor D.M * (D.margin^3)⁻¹
def low := floorForce D.M D.margin D.width
def last := min (D.delay/2) ((D.low * (D.delay/2) / D.high)/2)
def small := min D.margin (D.buffer D.last)
def threshold := D.small^4

lemma high_pos : 0 < D.high := mul_pos (factor_pos _) (inv_pos.mpr (pow_pos D.margin_pos 3))
lemma low_pos : 0 < D.low := floorForce_pos _ D.margin_pos D.width_pos
lemma last_pos : 0 < D.last := lt_min (half_pos D.delay_pos)
  (half_pos (div_pos (mul_pos D.low_pos (half_pos D.delay_pos)) D.high_pos))
lemma small_pos : 0 < D.small := lt_min D.margin_pos (D.buffer_pos _)
theorem threshold_pos : 0 < D.threshold := pow_pos D.small_pos _

lemma too_short : D.high * D.last < D.low * (D.delay/2) := by
  rw [mul_comm,← lt_div_iff₀ D.high_pos]
  exact (min_le_right _ _).trans_lt (half_lt_self
    (div_pos (mul_pos D.low_pos (half_pos D.delay_pos)) D.high_pos))

lemma small_le : D.threshold ≤ D.margin^4 :=
  pow_le_pow_left₀ D.small_pos.le (min_le_left _ _) 4

end Band

variable {D : Band}

theorem EndPair.thickness (H : EndPair D T q v) : D.threshold ≤ areaSq (distances (q 0)) := by
  by_contra! hh
  have hm := hh.trans_le D.small_le
  have hu : D.delay/2 ≤ T-D.last := by
    have hw : D.last ≤ D.delay/2 := min_le_left _ _
    linarith only [H.duration,hw]
  have ht := sub_lt_self T D.last_pos
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) := no_tie H hm hs
  have hs (s : ℝ) (h : s ∈ Icc 0 (T-D.last)) : force D.M (q s) ≠ 0 := by
    have h' : s ∈ Icc 0 T := ⟨h.1,h.2.trans ht.le⟩
    have ha := (H.safe D.last_pos h).mono (show D.small ≤ D.buffer D.last from min_le_right _ _)
    have hc := large_force D.M D.small_pos ha (H.diameter h') (hd _ h').le
      (flat_at H.toContact h' hh)
    exact abs_pos.mp ((floorForce_pos D.M D.small_pos D.width_pos).trans_le hc)
  have hi (s : ℝ) (h : s ∈ Icc 0 (D.delay/2)) : D.low ≤ |force D.M (q s)| := by
    have h' : s ∈ Icc 0 T := ⟨h.1,h.2.trans (hu.trans ht.le)⟩
    exact large_force D.M D.margin_pos (H.initial_part h) (H.diameter h')
      (hd _ h').le (flat_at H.toContact h' hm)
  have hb (s : ℝ) (h : s ∈ Ioo (T-D.last) T) : |force D.M (q s)| ≤ D.high := by
    have h' : s ∈ Icc 0 T := ⟨((half_pos D.delay_pos).le.trans hu).trans h.1.le,h.2.le⟩
    exact small_force D.M D.margin_pos (H.outer h').1 (H.outer h').2
  have hx := H.imbalance_impossible (half_pos D.delay_pos) hu ht hs hi D.high_pos hb
  rw [sub_sub_cancel] at hx
  exact D.too_short.not_ge hx

end ThreeBody.Release.Binary
