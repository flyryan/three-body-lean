module

public import Horizon.Step

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

variable {q v h : ℝ → ℝ} {b : ℝ} {n : ℕ}

/-- Normal displacement from a freely moving plane. -/
structure Normal (q v h : ℝ → ℝ) (b : ℝ) : Prop where
  pos : ∀ᶠ t in atTop, HasDerivAt q (v t) t
  vel : ∀ᶠ t in atTop, HasDerivAt v (h t / t^2 / t) t
  start : Tendsto q atTop (𝓝 b)
  stop : Tendsto v atTop (𝓝 0)

namespace Normal
variable (p : Normal q v h b)
include p

lemma weighted (l : Ready n h) : Ready n (fun t => t^2*v t) := by
  simpa only [sub_zero] using l.raise (r:=2) (by decide) p.vel p.stop

lemma speed (l : Ready n h) : Ready (n+1) (fun t => t*v t) := by
  refine (p.weighted l).shift.congr ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  field_simp

lemma feed : ∀ᶠ t in atTop, HasDerivAt q (t*v t/t) t := by
  filter_upwards [p.pos,eventually_gt_atTop 0] with t k e
  rwa [mul_div_cancel_left₀ _ e.ne']

lemma step (l : Ready n h) : Ready (n+1) q := by
  have z : Tendsto (fun t => t*v t) atTop (𝓝 0) := by
    obtain ⟨w,k⟩ := p.weighted l
    refine (k.value.div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t e
    simp only [id_eq]
    field_simp
  exact (p.speed l).keep z p.start p.feed

lemma lead_speed (l : Full h) : Head (fun t => t*v t) 0 := by
  have y : Full (fun t => t^2*v t) := fun n => p.weighted (l n)
  refine y.shift.congr ?_
  filter_upwards [eventually_gt_atTop 0] with t e
  field_simp

lemma lead (l : Full h) : Head q (PowerSeries.C b) :=
  (p.lead_speed l).keep p.start p.feed

end Normal

end Horizon
