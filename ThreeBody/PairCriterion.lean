module

public import ThreeBody.PairArc

/-! # Direction of the pair's initial turn is necessary for direct collapse -/
@[expose] public section
noncomputable section
open Set Real
open scoped RealInnerProductSpace
namespace ThreeBody
open Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E} {b : E}

theorem Axis.slope_nonneg (hq : triangle Q) (hp : 0 ≤ impulse M Q V) :
    0 ≤ slope M Q V :=
  mul_nonneg (div_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (mass_pos M).le (sq_nonneg _)))
    (positive M hq).le) hp

theorem Axis.torque_nonneg (hm : M.m₂ ≤ M.m₃) (hq : triangle Q)
    (hf : 0 < offset M Q) : 0 ≤ torque M Q := by
  unfold offset shear at hf
  rw [lt_div_iff₀ (sqrt_pos.mpr (positive M hq)),zero_mul] at hf
  exact mul_nonneg (force_pos hm hq hf).le (sqrt_nonneg _)

/-- Preservation up to the first lineup needs no collision assumption. -/
theorem Axis.Segment.outward (H : Segment M T q v) (hm : M.m₂ ≤ M.m₃)
    (hf : 0 < offset M (q 0)) (hg : 0 ≤ impulse M (q 0) (v 0))
    (ht : t ∈ Ico 0 T) : offset M (q 0) ≤ offset M (q t) := by
  exact barrier H.continuous.1 H.continuous.2
    (fun _ hs => (H.equations hs).1) (fun _ hs => (H.equations hs).2)
    (fun _ hs => slope_nonneg (H.rank _ (Ioo_subset_Ico_self hs)))
    (fun _ hs => torque_nonneg hm (H.rank _ (Ioo_subset_Ico_self hs))) hf hg ht

theorem Fall.turn_required (H : Fall M T q v) (hm : M.m₂ ≤ M.m₃)
    (hf : 0 < offset M (q 0)) : impulse M (q 0) (v 0) < 0 := by
  have G := Axis.of_fall H
  exact opposite G.continuous.1 G.continuous.2
    (fun _ hs => (G.equations hs).1) (fun _ hs => (G.equations hs).2)
    (fun _ hs => slope_nonneg (H.rank _ (Ioo_subset_Ico_self hs)))
    (fun _ hs => torque_nonneg hm (H.rank _ (Ioo_subset_Ico_self hs)))
    H.time (Axis.limit H) (target_nonpos hm) hf

/-- If body one projects beyond the center of the other two toward the
heavier end, their relative velocity must turn strictly away from it. -/
theorem Collapse.turn_test (H : Collapse M Q b T V) (hm : M.m₂ ≤ M.m₃)
    (hf : 0 < ⟪x Q,y M Q⟫) : turn (x Q) (y M Q) (x V) < 0 := by
  obtain ⟨_,q,v,G,rfl,rfl⟩ := H
  have hp := sqrt_pos.mpr (positive M (G.rank _ (left_mem_Ico.mpr G.time)))
  have hh := G.turn_required hm (div_pos hf hp)
  unfold impulse momentum at hh
  rwa [div_lt_iff₀ hp,zero_mul] at hh

theorem Axis.turn_scale (M : Masses) (Q V : Bodies E) (s : ℝ) :
    turn (x Q) (y M Q) (x (s • V)) = s*turn (x Q) (y M Q) (x V) := by
  simp only [turn,x,rightGap,Prod.smul_snd,Prod.smul_fst,← smul_sub,real_inner_smul_left]
  ring

theorem Axis.exclude_line (hm : M.m₂ ≤ M.m₃) (hf : 0 < ⟪x Q,y M Q⟫)
    (hz : turn (x Q) (y M Q) (x V) = 0) (s T : ℝ) (b : E) :
    ¬Collapse M Q b T (s • V) := by
  intro H
  have hh := H.turn_test hm hf
  rw [turn_scale,hz,mul_zero] at hh
  exact hh.false

end ThreeBody
