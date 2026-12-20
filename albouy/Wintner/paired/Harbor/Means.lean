module

public import Harbor.Bulk

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable [Fintype ι]
variable (r : Exterior m I q v u)
include r

lemma Exterior.inertial (i : ι) :
    Tendsto (fun t=>t⁻¹ • mean m u i (q t)) atTop (𝓝 (u i)) := by
  simpa only [Function.comp_def,mean_scale,mean_limit r.run.mass] using
    ((mean_cont m u i).tendsto u).comp r.limit

lemma Exterior.rate (i : ι) :
    Tendsto (fun t=>t^2 • mean m u i (acc m q t)) atTop (𝓝 (mean m u i (force m u))) := by
  refine ((force_cont m u i).tendsto.comp r.limit).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
  exact (congrArg (mean m u i) (force_rescale q m p)).trans (mean_scale _ _ _ _ _)

lemma Exterior.cloud (i : ι) :
    Tendsto (fun t=>mean m u i (v t)) atTop (𝓝 (u i)) := by
  refine tendsto_pi_nhds.mpr fun k=>?_
  refine (Horizon.Trend.limit (a:=mean m u i (force m u) k)
    (q:=fun t=>mean m u i (q t) k) (h:=fun t=>t^2 * mean m u i (acc m q t) k) ?_).1
  constructor
  · filter_upwards [r.late] with t p
    exact hasDerivAt_pi.mp (derivative_mean (r.run.first t p) m u i) k
  · filter_upwards [r.late,eventually_gt_atTop (0:ℝ)] with t p a
    convert hasDerivAt_pi.mp (derivative_mean (r.run.second t p) m u i) k using 1
    unfold acc
    field_simp
  · have eq (t : ℝ) : mean m u i (q t) k / t = (t⁻¹ • mean m u i (q t)) k := by
      simp [div_eq_mul_inv,mul_comm]
    simp_rw [eq]
    exact tendsto_pi_nhds.mp (r.inertial i) k
  · exact tendsto_pi_nhds.mp (r.rate i) k

end Harbor
