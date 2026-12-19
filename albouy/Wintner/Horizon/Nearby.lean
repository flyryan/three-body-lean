module

public import Horizon.Higher

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

variable {q v h x w j : ℝ → ℝ} {a b c d : ℝ} {s : ps}

lemma Normal.paired (p : Normal q v h b) (p' : Normal x w j b)
    (z : Head h s) (z' : Head j s) :
    Head (fun t => t*(q t-x t)) 0 ∧ Head (fun t => t^2*(v t-w t)) 0 := by
  have r : Head (fun t => t^2*(v t-w t)) 0 := by
    refine (z.cancel z').raise_zero (by decide) ?_ ?_
    · filter_upwards [p.vel,p'.vel] with t e f
      simpa only [sub_div] using e.fun_sub f
    simpa using p.stop.sub p'.stop
  refine ⟨r.raise_one ?_ ?_,r⟩
  · filter_upwards [p.pos,p'.pos,eventually_gt_atTop 0] with t e f pos
    convert e.fun_sub f using 1
    field_simp
  simpa using p.start.sub p'.start

lemma Trend.paired (p : Trend q v h b a) (p' : Trend x w j b a)
    (z : Head h s) (z' : Head j s) (l : Tendsto (fun t => q t-x t) atTop (𝓝 d)) :
    Head (fun t => q t-x t) (pc d) ∧ Head (fun t => t*(v t-w t)) 0 := by
  have r : Head (fun t => t*(v t-w t)) 0 := by
    refine (z.cancel z').raise_one ?_ ?_
    · filter_upwards [p.vel,p'.vel] with t e f
      simpa only [sub_div] using e.fun_sub f
    simpa using p.limit.1.sub p'.limit.1
  refine ⟨r.keep l ?_,r⟩
  filter_upwards [p.pos,p'.pos,eventually_gt_atTop 0] with t e f pos
  rw [mul_div_cancel_left₀ _ pos.ne']
  exact e.fun_sub f

end Horizon
