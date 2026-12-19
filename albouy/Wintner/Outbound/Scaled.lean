module

public import Outbound.Primitive
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section
noncomputable section
namespace Outbound
open Set Filter Topology Polynomial

open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u b c : E} {F : E → E} {h k : ℝ → E} {a d s t : ℝ}

def work (h : ℝ → E) (s : ℝ) := (2*s) • h s
def floorTerm (b c : E) (s : ℝ) := s • b + (2*(s*Real.log s)) • c
def scaled (u b c : E) (h : ℝ → E) (s : ℝ) :=
  u + s • floorTerm b c s + integ (work h) s
def control (b c : E) (s : ℝ) := ‖floorTerm b c s‖ + 2*s

lemma cont_work (l : Continuous h) : Continuous (work h) := by
  unfold work
  fun_prop

lemma floor_cont (b c : E) : Continuous (floorTerm b c) :=
  continuous_id.smul continuous_const |>.add
    ((continuous_const.mul Real.continuous_mul_log).smul continuous_const)

lemma control_cont (b c : E) : Continuous (control b c) :=
  (floor_cont b c).norm.add (continuous_const.mul continuous_id)

@[simp] lemma control_zero (b c : E) : control b c 0=0 := by simp [control,floorTerm]

lemma scaled_cont (u b c : E) (l : Continuous h) (z : 0≤a) :
    ContinuousOn (scaled u b c h) (Icc 0 a) :=
  (continuous_const.add (continuous_id.smul (floor_cont b c))).continuousOn.add
    (cont_integ z (cont_work l).continuousOn)

lemma work_bound (z : 0≤s) (k : ∀ t∈Icc 0 s, ‖h t‖≤d) :
    ‖integ (work h) s‖≤(2*s)*d*s := by
  apply integ_bound z
  intro t p
  rw [work,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by norm_num) p.1)]
  exact mul_le_mul (by linarith [p.2]) (k _ p) (norm_nonneg _) (by positivity)

lemma scaled_bound (u b c : E) (l : UnitPath h) (z : 0≤s) :
    dist (scaled u b c h s) u≤s*control b c s := by
  have a := work_bound (h:=h) (d:=1) z (fun t _ => l.2 t)
  rw [scaled,dist_eq_norm,add_assoc,add_sub_cancel_left,control]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z]
  linarith

lemma scaled_gap (u b c : E) (lh : Continuous h) (lk : Continuous k)
    (w : ∀ t,dist (h t) (k t)≤d) (z : 0≤s) :
    dist (scaled u b c h s) (scaled u b c k s) ≤ (2*s)*d*s := by
  rw [scaled,scaled,dist_add_left]
  apply gap_integ (a:=s) ⟨z,le_rfl⟩ (cont_work lh).continuousOn (cont_work lk).continuousOn
  intro t p
  rw [work,work,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) p.1),←dist_eq_norm]
  exact mul_le_mul (by linarith [p.2]) (w t) dist_nonneg (by positivity)

end Outbound
