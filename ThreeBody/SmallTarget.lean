module

public import ThreeBody.ScaleGravity

/-! # A release with fixed energy cannot reach a very small triangle immediately -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

lemma price (hh : 0 < h) (x : Domain E M h × unitInterval) :
    gapBound M h ≤ √(P.clock x * lengthCost M h) + ‖P.sample x‖ := by
  let s := distances (P.q x.1 0)
  have hu : gapBound M h ≤ ‖s‖ := by
    have hf : gapBound M h ≤ s.1 := (gaps_by_binding
      ((P.path x.1).rank 0 (left_mem_Ico.mpr (P.positive_time _))) hh (P.energy x.1).le).1
    rw [Prod.norm_def]
    exact (hf.trans (le_abs_self s.1)).trans (le_max_left _ _)
  have hb := P.distance_cost hh (left_mem_Icc.mpr (P.positive_time x.1).le) (P.clock_mem x)
  rw [sub_zero,abs_of_nonneg (P.clock_mem x).1,dist_comm,dist_eq_norm] at hb
  have hw := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_sq (norm_nonneg _)] at hw
  exact hu.trans ((norm_le_norm_sub_add s (P.sample x)).trans (add_le_add_left hw _))

theorem first_scale (M : Masses) (s : Triple) (hb : 0 < b) (T : ℝ) :
    ∃ a ∈ Ioo 0 b, √(factor a*T * lengthCost M 1) + ‖a • s‖ < gapBound M 1 := by
  have hc : Continuous (fun a : ℝ => √(factor a*T * lengthCost M 1) + ‖a • s‖) :=
    ((factor_cont.mul continuous_const).mul continuous_const).sqrt.add
      (continuous_id.smul continuous_const).norm
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  simp only [factor,zero_mul,sqrt_zero,zero_smul,norm_zero,add_zero] at ht
  exact ((show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 b from Ioo_mem_nhdsGT hb).and
    (ht.eventually (gt_mem_nhds (gapBound_pos M zero_lt_one)))).exists

end Family

end Slice

end ThreeBody.Release
