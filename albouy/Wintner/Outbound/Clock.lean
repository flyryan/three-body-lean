module

public import Outbound.Derivatives

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

def clock (t : ℝ) := Real.sqrt t⁻¹

lemma clock_pos (z : 0<t) : 0<clock t := Real.sqrt_pos.mpr (by positivity)
lemma clock_square (z : 0<t) : clock t ^ 2=t⁻¹ := Real.sq_sqrt (by positivity)
lemma clock_mul (z : 0<t) : t * clock t ^ 2=1 := by
  rw [clock_square z,mul_inv_cancel₀ z.ne']
lemma clock_log (z : 0<t) : 2*Real.log (clock t) = -Real.log t := by
  rw [clock,Real.log_sqrt (by positivity),Real.log_inv]
  ring
lemma clock_limit : Tendsto clock atTop (𝓝 0) := by
  unfold clock
  simpa only [Real.sqrt_zero,Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))

lemma clock_small (p : 0<a) : ∀ᶠ t in atTop,0<t ∧ clock t∈Ioo 0 a := by
  filter_upwards [eventually_gt_atTop 0,clock_limit.eventually (gt_mem_nhds p)]
    with t z w
  exact ⟨z,clock_pos z,w⟩

lemma clock_d (z : 0<t) : HasDerivAt clock (-(clock t)^3/2) t := by
  have f := ((hasDerivAt_id' t).fun_inv z.ne').sqrt (inv_ne_zero z.ne')
  convert f using 1
  · rfl
  change -clock t ^ 3 / 2 = _ / (2*clock t)
  have w := clock_pos z
  field_simp
  nlinarith [congrArg (·^2) (clock_mul z)]

end Outbound
