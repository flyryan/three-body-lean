module

public import Horizon.Trend

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {q v h : ℝ → ℝ} {a b : ℝ} {n r : ℕ}

lemma Ready.raise (x : Ready n h) (e : 0<r)
    (d : ∀ᶠ t in atTop, HasDerivAt v (h t / t^r / t) t) (l : Tendsto v atTop (𝓝 b)) :
    Ready n (fun t => t^r*(v t-b)) := by
  obtain ⟨p,w⟩ := x
  exact ⟨_,w.raise e d l⟩

lemma Trend.next (f : Trend q v h b a) (x : Ready n h) :
    Ready n (fun t => t*(v t-b)) := by
  simpa only [pow_one] using x.raise (r:=1) (by decide) (by simpa only [pow_one] using f.vel)
    f.limit.1

lemma Trend.shift_vel (f : Trend q v h b a) (x : Ready n h) :
    Ready (n+1) v := by
  refine ((f.next x).shift.add (ready_const _ b)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  rw [mul_div_cancel_left₀ _ e.ne',sub_add_cancel]

lemma Trend.offset (f : Trend q v h b a) (k : Quick 1 (fun t => h t-a)) (x : Ready n h) :
    Ready n (intercept q v a) := by
  obtain ⟨s,l⟩ := f.intercept_limit k
  exact ((ready_const n a).sub x).keep (by simpa using tendsto_const_nhds (x:=a) |>.sub f.force)
    l f.intercept_deriv

lemma position (q v : ℝ → ℝ) (a : ℝ) :
    (fun t => v t+intercept q v a t/t-a*(Real.log t/t)) =ᶠ[atTop] (fun t => q t/t) := by
  filter_upwards [eventually_gt_atTop 0] with t e
  unfold intercept
  field_simp
  ring

lemma Trend.step (f : Trend q v h b a) (k : Quick 1 (fun t => h t-a)) (x : Ready n h) :
    Ready (n+1) (fun t => q t/t) :=
  (((f.shift_vel x).add (f.offset k x).shift).sub
    ((ready_const _ a).mul (head_log.full _))).congr (position q v a)

lemma Trend.head_vel (f : Trend q v h b a) (x : Full h) :
    Head v (PowerSeries.C b) := by
  have z : Full (fun t => t*(v t-b)) := fun n => f.next (x n)
  rw [←zero_add (PowerSeries.C b)]
  refine (z.shift.add (head_const b)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  rw [mul_div_cancel_left₀ _ e.ne',sub_add_cancel]

lemma Trend.head_pos (f : Trend q v h b a) (k : Quick 1 (fun t => h t-a)) (x : Full h) :
    Head (fun t => q t/t) (PowerSeries.C b-PowerSeries.C a*PowerSeries.X) := by
  have z : Full (intercept q v a) := fun n => f.offset k (x n)
  simpa only [add_zero] using
    (((f.head_vel x).add z.shift).sub ((head_const a).mul head_log)).congr (position q v a)

end Horizon
