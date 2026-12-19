module

public import Horizon.Shift

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {q v h : ℝ → ℝ} {a b c : ℝ}

/-- A first-order tail with a limiting inverse-square coefficient. -/
lemma first_tail (e : ∀ᶠ t in atTop, HasDerivAt v (h t / t / t) t)
    (u : Tendsto h atTop (𝓝 a)) :
    ∃ b, Tendsto v atTop (𝓝 b) ∧ Tendsto (fun t => t*(v t-b)) atTop (𝓝 (-a)) := by
  have d : ∀ᶠ t in atTop, HasDerivAt (fun s => v s + a/s) ((h t-a)/t/t) t := by
    filter_upwards [e,eventually_gt_atTop 0] with t y ht
    have w : HasDerivAt (fun s => a/s) (-a/t/t) t := by
      convert (hasDerivAt_const t a).fun_div (hasDerivAt_id' t) ht.ne' using 1
      field_simp
      ring
    rw [sub_div,sub_div,sub_eq_add_neg,←neg_div,←neg_div]
    exact y.fun_add w
  have lim : Tendsto (fun t : ℝ => t^(1:ℝ)*(t*((h t-a)/t/t))) atTop (𝓝 0) := by
    have k := u.sub_const a
    rw [sub_self] at k
    refine k.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.rpow_one]
    field_simp
  obtain ⟨x,r⟩ := integrated one_pos d lim
  have w : Tendsto (fun t => t*(v t-x)) atTop (𝓝 (-a)) := by
    have z := r.sub_const a
    rw [zero_sub] at z
    refine z.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [Real.rpow_one]
    field_simp
    ring
  refine ⟨x,?_,w⟩
  have k := (w.div_atTop tendsto_id).add_const x
  rw [zero_add] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp [ht.ne']

lemma slope (e : ∀ᶠ t in atTop, HasDerivAt q (v t) t)
    (u : Tendsto (fun t => t*(v t-b)) atTop (𝓝 a)) :
    Quick 1 (fun t => q t / t - b) := by
  let c := |a|+1
  have m : ∀ᶠ t in atTop, ∃ α r : ℝ, HasDerivAt (fun s => q s-s*b) α t ∧
      HasDerivAt (fun s => c * Real.log s) r t ∧ |α| ≤ r := by
    filter_upwards [e,u.abs.eventually (gt_mem_nhds (show |a|<c from lt_add_one _)),
      eventually_gt_atTop (0:ℝ)] with t h z ht
    refine ⟨_,_,h.fun_sub ((hasDerivAt_id' _).mul_const b),
      (Real.hasDerivAt_log ht.ne').const_mul c,?_⟩
    change |t*(v t-b)| < c at z
    rw [abs_mul,abs_of_pos ht] at z
    rw [one_mul,←div_eq_mul_inv,le_div_iff₀ ht,mul_comm]
    exact z.le
  obtain ⟨k,d⟩ := eventually_atTop.mp m
  let p : ℝ[X] := C (|q k-k*b|-c*Real.log k)+C c*X
  have y := beats p (r:=1/2) (by norm_num)
  rw [Quick,tendsto_zero_iff_norm_tendsto_zero]
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ y
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop k] with t ht et
  rw [pow_one,←Real.sqrt_eq_rpow]
  have x : √t * (q t/t-b) = (q t-t*b)/√t := by
    field_simp
    rw [Real.sq_sqrt ht.le]
  rw [x,abs_div,abs_of_pos (Real.sqrt_pos.mpr ht)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have j := difference d le_rfl et
  simp only [p,eval_add,eval_C,eval_mul,eval_X]
  linarith [abs_sub_abs_le_abs_sub (q t-t*b) (q k-k*b)]

end Horizon
