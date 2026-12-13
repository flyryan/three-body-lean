module

public import ThreeBody.LineSpin

/-! # Strict comparisons at the instant of the first lineup -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

theorem FirstLine.projection_end (H : FirstLine M T q v)
    (hm : M.m₂ ≤ M.m₃) (hp : 0 < ⟪x (q 0),y M (q 0)⟫) :
    0 < ⟪x (q T),y M (q T)⟫ := by
  have hf : 0 < offset M (q 0) :=
    div_pos hp (sqrt_pos.mpr (positive M (H.rank 0 (left_mem_Ico.mpr H.time))))
  have hi (u : ℝ) (hu : u ∈ Ioo 0 T) : 0 < ⟪x (q u),y M (q u)⟫ :=
    by
      have hh := hf.trans_le ((H.earlier hu).outward hm hf (right_mem_Icc.mpr hu.1.le))
      rwa [offset,shear,lt_div_iff₀ (sqrt_pos.mpr (positive M (H.rank u (Ioo_subset_Ico_self hu)))),zero_mul] at hh
  have hg (u : ℝ) (hu : u ∈ Ioo 0 T) : 0 < gap (q u) := by
    have hh := closer hm (hi u hu)
    exact sub_pos.mpr (pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : 2 ≠ 0))
  have hq := (H.speed T (right_mem_Icc.mpr H.time.le)).continuousAt
  have ht : ContinuousAt (fun t => ⟪x (q t),y M (q t)⟫) T := by
    unfold y x rightGap;fun_prop
  have hw : 0 ≤ ⟪x (q T),y M (q T)⟫ := ge_of_tendsto (ht.continuousWithinAt (s := Iio T))
    (eventually_of_mem (Ioo_mem_nhdsLT H.time) fun u hu => (hi u hu).le)
  apply hw.lt_of_ne
  intro hz
  have ha := area_eq M (q T)
  have he : (Round.sides (q T)).det = 0 := H.finish
  rw [he,mul_zero,area2,← hz,zero_pow (by decide : 2 ≠ 0),sub_zero] at ha
  have hx : 0 < ‖x (q T)‖ := (H.ordinary T (right_mem_Icc.mpr H.time.le)).2.1
  exact (mul_pos (sq_pos_of_pos hx)
    (sq_pos_of_pos (norm_pos_iff.mpr (H.off_center hg)))).ne' ha

theorem FirstLine.positive_end (H : FirstLine M T q v)
    (hm : M.m₂ ≤ M.m₃)
    (hp : (M.m₃-M.m₂)*d23 (q 0) < (M.m₂+M.m₃)*gap (q 0)) : 0 < gap (q T) := by
  have hh : 0 < ⟪x (q 0),y M (q 0)⟫ := by
    unfold gap at hp
    linarith only [projection M (q 0),hp]
  have he := closer hm (H.projection_end hm hh)
  exact sub_pos.mpr (pow_lt_pow_left₀ he (norm_nonneg _) (by decide : 2 ≠ 0))

theorem FirstLine.equal_end (H : FirstLine M T q v)
    (hm : M.m₂ = M.m₃) (hp : 0 < gap (q 0)) : 0 < gap (q T) :=
  H.positive_end hm.le (by rw [hm,sub_self,zero_mul]; exact mul_pos (add_pos M.h₃ M.h₃) hp)

theorem FirstLine.product_end (H : FirstLine M T q v)
    (hm : M.m₂ = M.m₃) (hp : gap (q 0) ≠ 0) : 0 < gap (q 0)*gap (q T) := by
  rcases hp.lt_or_gt with h|h
  · have he (X : Bodies E) : gap (Relabel.flip X) = -gap X := by
      simp [gap,d12,d13,Relabel.flip]
    have hi := H.reverse.equal_end (show (Relabel.reverse M).m₂ =
      (Relabel.reverse M).m₃ from hm.symm) (by rw [he];exact neg_pos.mpr h)
    rw [he] at hi
    exact mul_pos_of_neg_of_neg h (neg_pos.mp hi)
  exact mul_pos h (H.equal_end hm h)

theorem FirstLine.order_end (H : FirstLine M T q v) (he : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (h : scalene (q 0)) : SameOrder (q 0) (q T) := by
  have h₀ := H.product_end he.2 (sub_ne_zero.mpr h.1)
  have h₁ := H.cycle.product_end (he.1.trans he.2).symm (sub_ne_zero.mpr (cycle_scalene h).1)
  have h₂ := H.cycle.cycle.product_end he.1
    (sub_ne_zero.mpr (cycle_scalene (cycle_scalene h)).1)
  rw [gap_cycle,gap_cycle] at h₁
  rw [gap_twice,gap_twice] at h₂
  exact ⟨h₀,h₁,h₂⟩

theorem FirstLine.order_through (H : FirstLine M T q v) (he : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (h : scalene (q 0)) (ht : t ∈ Icc 0 T) : SameOrder (q 0) (q t) := by
  rcases ht.2.eq_or_lt with hT|hT
  · rw [hT];exact H.order_end he h
  obtain ⟨s,hs,hts⟩ := exists_between hT
  exact (H.earlier ⟨ht.1.trans_lt hs,hts⟩).same_order he h ⟨ht.1,hs.le⟩

end ThreeBody.Release
