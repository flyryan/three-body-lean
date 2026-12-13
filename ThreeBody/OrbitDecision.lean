module

public import ThreeBody.OrbitContinuity
public import ThreeBody.TiltAll

/-! # A single angular boundary decides which body is in the middle, or whether two collide -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

lemma order_of_difference (hl : lineup Q) (hs : SmallPair Q)
    (hd : 0 < c → 0 < difference Q) (hn : c < 0 → difference Q < 0)
    (hc : c ≠ 0) : InOrder Q c := by
  have ha : 0 < left Q := (norm_nonneg _).trans_lt hs.1
  have hb : 0 < right Q := (norm_nonneg _).trans_lt hs.2
  have hx : 0 < ‖x Q‖ := by
    by_contra! hh
    have hp : PairHit Q := ⟨(sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))).symm,
      fun hu => ha.ne' (by rw [left,hu,sub_self,norm_zero])⟩
    have hz : difference Q = 0 := sub_eq_zero.mpr ((hit_iff hl hs).mp hp)
    exact hc.lt_or_gt.elim (fun h => (hn h).ne hz) (fun h => (hd h).ne' hz)
  have ho : Sundman.ordinary Q := ⟨ha,hx,by rw [gap_sum]; exact hb⟩
  have ht : left Q + ‖x Q‖ = right Q ∨ left Q + right Q = ‖x Q‖ ∨
    ‖x Q‖ + right Q = left Q := line_distances hl
  unfold difference at hd hn
  refine ⟨ho,?_,?_⟩
  · intro h
    rcases ht with he|he|he <;> linarith only [he,hx,hd h,hs.1,hb]
  intro h
  rcases ht with he|he|he <;> linarith only [he,hx,hn h,hs.1,hb]

variable [CompleteSpace E]

theorem classify (A : Axes E) (M : Masses) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ Q : Bodies E, triangle Q → ratio M Q = e →
      (PairHit (landing M Q) ↔ cosine M Q = binaryAngle A M e) ∧
      (cosine M Q ≠ binaryAngle A M e →
        InOrder (landing M Q) (cosine M Q - binaryAngle A M e)) := by
  filter_upwards [angle_spec A M,switch_interval A M,uniform_endpoint E M]
    with e hb hs hu Q hq he
  have hc := cosine_strict M hq
  have ho := hu _ hq he
  have hp := inv_pos.mpr (inner_pos hq)
  have hh := reading_at A M hq
  rw [he] at hh
  constructor
  · rw [← hb.2.2 _ hc,hh,mul_eq_zero,or_iff_right hp.ne',difference,sub_eq_zero,hit_iff ho.1 ho.2]
  intro hn
  apply order_of_difference ho.1 ho.2 _ _ (sub_ne_zero.mpr hn)
  · intro h
    have h₁ := (hs _ hc).2 (sub_pos.mp h)
    rw [hh] at h₁
    exact pos_of_mul_pos_right h₁ hp.le
  intro h
  have h₁ := (hs _ hc).1 (sub_neg.mp h)
  rw [hh] at h₁
  exact neg_of_mul_neg_right h₁ hp.le

theorem threshold (A : Axes E) (M : Masses) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e ∈ Ioo (0:ℝ) e₀,
      ContinuousAt (binaryAngle A M) e ∧ |binaryAngle A M e| < 1 ∧
      (∀ Q : Bodies E, triangle Q → ratio M Q = e →
        (PairHit (landing M Q) ↔ cosine M Q = binaryAngle A M e) ∧
        (cosine M Q ≠ binaryAngle A M e →
          InOrder (landing M Q) (cosine M Q - binaryAngle A M e))) := by
  obtain ⟨b,hb,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((binary_continuous A M).and ((angle_spec A M).and (classify A M)))
  refine ⟨b,hb,?_⟩
  intro e he
  have h := hi he
  exact ⟨h.1,h.2.1.1,h.2.2⟩

end Far

end ThreeBody.Release
