module

public import ParabolicEscape.Coast

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u A B Y x y : E} {F : E→E} {a d s t : ℝ} {h : ℝ→E}

def effect (F:E→E) (u A B Y:E) (s:ℝ) (x:E) :=
  (s^3)⁻¹ • (F (point u A B Y s x)-F u)

@[simp] lemma effect_zero (F:E→E) (u A B Y x:E) : effect F u A B Y 0 x=0 := by
  simp [effect]

structure Flat (F:E→E) (u A:E) : Prop where
  smooth : ContDiffAt ℝ 2 F u
  cancel : HasDerivAt (fun s:ℝ=>F (u+s • A)) 0 0

variable {K:ℝ≥0} {U:Set E}

lemma effect_lip (k : LipschitzOnWith K F U)
    (ex : point u A B Y s x ∈ U) (ey : point u A B Y s y ∈ U) :
    dist (effect F u A B Y s x) (effect F u A B Y s y) ≤
      ((K:ℝ)*|s|^6)*dist x y := by
  by_cases h:s=0
  · subst s; simp
  rw [effect,effect,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,
    ←dist_eq_norm,dist_sub_right]
  refine (mul_le_mul_of_nonneg_left (k.dist_le_mul _ ex _ ey) (by positivity)).trans ?_
  rw [point_diff]
  exact le_of_eq (by field_simp)

lemma effect_limit (B Y : E) (f : Flat F u A) (b:UnitPath h) :
    Tendsto (fun s=>effect F u A B Y s (h s)) (𝓝[>] 0) (𝓝 0) := by
  have c : ContDiffAt ℝ 2 (fun t:ℝ=> F (u+t • A)) 0 :=
    ContDiffAt.comp (f:=fun t:ℝ=>u+t • A) _ (by simpa using f.smooth) (by fun_prop)
  have cz := cancels c f.cancel
  simp only [zero_smul,add_zero] at cz
  obtain ⟨K,U,n,k⟩:=(f.smooth.of_le (by norm_num : (1:WithTop ℕ∞)≤2)).exists_lipschitzOnWith
  have v : Tendsto (fun s:ℝ => u+s^2 • A) (𝓝[>] 0) (𝓝 u) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun s:ℝ=>u+s^2 • A) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0)
  have w : Tendsto (fun s=>point u A B Y s (h s)) (𝓝[>] 0) (𝓝 u) := by
    simpa [ContinuousWithinAt] using (point_cont u A B Y b.1).continuousWithinAt (x:=0) (s:=Ioi 0)
  have z : Tendsto (fun s=>shift B Y s + s^6 • h s) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun s=>shift B Y s+s^6 • h s)
      from (shift_cont B Y).add ((continuous_id'.pow 6).smul b.1)).continuousWithinAt
        (x:=0) (s:=Ioi 0)
  have q : Tendsto (fun s=> (K:ℝ)*‖shift B Y s+s^6 • h s‖) (𝓝[>] 0) (𝓝 0) := by
    simpa using z.norm.const_mul (K:ℝ)
  have r:=q.add cz.norm
  rw [norm_zero,add_zero] at r
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (.of_forall fun _=>norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin,w.eventually n,v.eventually n] with s r i j
  change 0<s at r
  refine (norm_le_norm_sub_add _ ((s^3)⁻¹ • (F (u+s^2 • A)-F u))).trans ?_
  apply add_le_add_left
  rw [effect,←dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_pow,←dist_eq_norm,
    dist_sub_right]
  have t:=k.dist_le_mul _ i _ j
  have hh : dist (point u A B Y s (h s)) (u+s^2 • A) =
      |s|^3*‖shift B Y s+s^6 • h s‖ := by
    rw [point,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_pow]
  rw [hh] at t
  refine (mul_le_mul_of_nonneg_left t (by positivity : 0≤(|s|^3)⁻¹)).trans ?_
  exact le_of_eq (by rw [abs_of_pos r];field_simp)

end ParabolicEscape
