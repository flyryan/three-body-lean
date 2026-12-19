module

public import Outbound.Clock

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

def position (F : E → E) (u b : E) (h : ℝ → E) (t : ℝ) :=
  t • scaled u b (F u) h (clock t)

def speed (F : E → E) (u b : E) (h : ℝ → E) (t : ℝ) := drift F u b h (clock t)

namespace Solution
variable (l : Solution F u b h a)
include l

lemma first (z : 0<t) (e : clock t∈Ioo 0 a) :
    HasDerivAt (position F u b h) (speed F u b h t) t := by
  have g := (hasDerivAt_id' t).smul ((l.diff_scaled e).scomp t (clock_d z))
  convert g using 1
  · rfl
  simp only [speed,drift,Function.comp_apply,one_smul,smul_smul,
    show t * (-(clock t)^3 / 2 * (2 * clock t))= -(clock t)^2 from by
      linear_combination -clock t^2 * clock_mul z]
  rw [neg_smul,add_comm,sub_eq_add_neg]

lemma second (z : 0<t) (e : clock t∈Ioo 0 a) :
    HasDerivAt (speed F u b h) ((t⁻¹)^2 • F (scaled u b (F u) h (clock t))) t := by
  convert (l.diff_drift e).scomp t (clock_d z) using 1
  · rfl
  rw [smul_smul,show (-(clock t)^3/2)*(-2 * clock t)=(t⁻¹)^2 by
    rw [←clock_square z]; ring]

omit [CompleteSpace E] in
lemma trend :
    Tendsto (fun t => t⁻¹ • position F u b h t) atTop (𝓝 u) := by
  have d := scaled_cont u b (F u) l.path.1 l.pos.le 0 (left_mem_Icc.mpr l.pos.le)
  have k : Tendsto clock atTop (𝓝[Icc 0 a] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨clock_limit,(clock_small l.pos).mono
      fun _ e => Ioo_subset_Icc_self e.2⟩
  have f := d.tendsto.comp k
  rw [show scaled u b (F u) h 0=u by rw [scaled,zero_smul,integ_zero,add_zero,add_zero]] at f
  refine f.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  rw [position,inv_smul_smul₀ e.ne'];rfl
end Solution

end Outbound
