module

public import ThreeBody.DropSpin
public import ThreeBody.SideDifference

/-! # Ordering two arms in a triangle released from rest -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E} {T t : ℝ} {q v : ℝ → Bodies E}

lemma offset_cont (M : Masses) (hq : triangle Q) : ContinuousAt (offset M) Q := by
  have hx : Continuous (x (E := E)) := by unfold x rightGap; fun_prop
  have hy : Continuous (y (E := E) M) := by unfold y; fun_prop
  exact ((hx.inner (𝕜 := ℝ) hy).continuousAt).div
    ((((hx.norm.pow 2).mul (hy.norm.pow 2)).sub ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt.continuousAt)
    (sqrt_pos.mpr (positive M hq)).ne'

theorem offset_iff (M : Masses) (hq : triangle Q) :
    0 < offset M Q ↔ (M.m₃-M.m₂)*d23 Q < (M.m₂+M.m₃)*gap Q := by
  rw [offset,shear,lt_div_iff₀ (sqrt_pos.mpr (positive M hq)),zero_mul,gap]
  constructor <;> intro h <;> linarith only [projection M Q,h]

lemma impulse_zero (M : Masses) (Q : Bodies E) : impulse M Q 0 = 0 := by
  simp [impulse,momentum,turn,x,rightGap]

theorem Drop.outward (H : Drop M T q v) (hm : M.m₂ ≤ M.m₃)
    (hf : 0 < offset M (q 0)) (ht : t ∈ Icc 0 T) : offset M (q 0) ≤ offset M (q t) := by
  have hh : 0 ≤ impulse M (q 0) (v 0) := by rw [H.rest,impulse_zero]
  rcases ht.2.eq_or_lt with he|he
  · subst t
    have hq := H.speed T ht
    have hl : ContinuousAt (fun a => offset M (q a)) T :=
      (offset_cont M (H.rank T ht)).comp hq.continuousAt
    exact ge_of_tendsto (hl.continuousWithinAt (s := Iio T))
      (eventually_of_mem (Ico_mem_nhdsLT H.time) fun _ h =>
        H.segment.outward hm hf hh h)
  exact H.segment.outward hm hf hh ⟨ht.1,he⟩

/-- Even for unequal masses there is a region in which the two arms
cannot exchange order before the first alignment. -/
theorem Drop.keep_order (H : Drop M T q v) (hm : M.m₂ ≤ M.m₃)
    (h : (M.m₃-M.m₂)*d23 (q 0) < (M.m₂+M.m₃)*gap (q 0)) (ht : t ∈ Icc 0 T) :
    0 < gap (q t) := by
  have hh := (offset_iff M (H.rank 0 (left_mem_Icc.mpr H.time.le))).mpr h
  have hp := (offset_iff M (H.rank t ht)).mp (hh.trans_le (H.outward hm hh ht))
  have hzero : 0 ≤ (M.m₃-M.m₂)*d23 (q t) := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg _)
  exact pos_of_mul_pos_right (hzero.trans_lt hp) (add_pos M.h₂ M.h₃).le

theorem Drop.equal_order (H : Drop M T q v) (hm : M.m₂ = M.m₃)
    (h : 0 < gap (q 0)) (ht : t ∈ Icc 0 T) : 0 < gap (q t) :=
  H.keep_order hm.le (by rw [hm,sub_self,zero_mul]; exact mul_pos (add_pos M.h₃ M.h₃) h) ht

theorem Drop.order_product (H : Drop M T q v) (hm : M.m₂ = M.m₃)
    (h : gap (q 0) ≠ 0) (ht : t ∈ Icc 0 T) : 0 < gap (q 0)*gap (q t) := by
  rcases h.lt_or_gt with h|h
  · have he (X : Bodies E) : gap (Relabel.flip X) = -gap X := by
      simp [gap,d12,d13,Relabel.flip]
    have hi := H.reverse.equal_order (show (Relabel.reverse M).m₂ =
      (Relabel.reverse M).m₃ from hm.symm) (by rw [he];exact neg_pos.mpr h) ht
    rw [he] at hi
    exact mul_pos_of_neg_of_neg h (neg_pos.mp hi)
  exact mul_pos h (H.equal_order hm h ht)

end ThreeBody.Release
