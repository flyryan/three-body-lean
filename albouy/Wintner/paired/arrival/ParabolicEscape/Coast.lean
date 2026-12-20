module

public import ParabolicEscape.Cancel
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u A B Y x y : E} {F : E→E} {a d s t : ℝ} {h : ℝ→E}

/-- The small part of the exterior argument after the first two scales. -/
def shift (B Y : E) (s : ℝ) := s^3 • B + (6*s^2*(s*Real.log s)) • Y
def point (u A B Y : E) (s : ℝ) (x : E) :=
  (u + s^2 • A) + s^3 • (shift B Y s + s^6 • x)

@[simp] lemma shift_zero (B Y : E) : shift B Y 0=0 := by simp [shift]
@[simp] lemma point_zero (u A B Y x : E) : point u A B Y 0 x=u := by simp [point]

@[fun_prop] lemma shift_cont (B Y : E) : Continuous (shift B Y) :=
  ((continuous_id.pow 3).smul continuous_const).add
    (((continuous_const.mul (continuous_id.pow 2)).mul Real.continuous_mul_log).smul
      continuous_const)

theorem point_cont (u A B Y : E) (c : Continuous h) :
    Continuous (fun s => point u A B Y s (h s)) := by
  unfold point
  fun_prop

lemma point_diff (u A B Y : E) (x y:E) (s:ℝ) :
    dist (point u A B Y s x) (point u A B Y s y) = |s|^9 * dist x y := by
  simp only [point,dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_pow]
  ring

lemma point_close (u A B Y : E) (s:ℝ) (e : ‖x‖≤1) :
    dist (point u A B Y s x) u ≤ |s|^9+dist (point u A B Y s 0) u := by
  apply (dist_triangle _ (point u A B Y s 0) _).trans
  rw [point_diff,dist_zero_right]
  exact add_le_add_left (mul_le_of_le_one_right (by positivity) e) _

theorem point_near (A B Y : E) {U:Set E} (w : U∈𝓝 u) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ x,‖x‖ ≤ 1 → point u A B Y s x ∈ U := by
  obtain ⟨r,p,b⟩:=Metric.mem_nhds_iff.mp w
  have c : Continuous (fun s:ℝ=> |s|^9 + dist (point u A B Y s 0) u) :=
    (continuous_id'.abs.pow 9).add ((point_cont u A B Y continuous_const).dist continuous_const)
  have z := c.tendsto 0
  simp only [abs_zero,zero_pow (by decide : (9:ℕ)≠0),point_zero,dist_self,zero_add] at z
  filter_upwards [z.eventually (gt_mem_nhds p)] with s k x e
  exact b (mem_ball.mpr ((point_close u A B Y s e).trans_lt k))

end ParabolicEscape
