import TailKernelAverage

/-! Two nonsingular primitives give the exact integral and its derivative. -/
namespace Three.TailKernel
noncomputable section
open PathForce RealPhase Filter Topology Set MeasureTheory
variable {f g : Seg} {a b : J}

def second (f : Seg) : Seg := coordR ^ 2 * f
def moment (f : Seg) := area (second f)

theorem second_value (f : Seg) (r : J) : second f r = (r:ℝ)^2 * f r := by
  simp only [second, ContinuousMap.mul_apply, ContinuousMap.pow_apply]
  rfl

theorem second_zoom (f : Seg) (r : J) :
    (second f).comp (zoom r) = ((r:ℝ)^2) • second (f.comp (zoom r)) := by
  ext t
  rw [ContinuousMap.smul_apply, ContinuousMap.comp_apply, second_value, second_value,
    ContinuousMap.comp_apply, smul_eq_mul, show (zoom r t : ℝ)=(r:ℝ)*t from rfl]
  ring

theorem moment_rate (f : Seg) (r : J) :
    HasDerivAt (moment f) ((r:ℝ)^2 * f r) (r:ℝ) := by
  have e := rate (second f) r
  rw [clip_coe, second_value] at e
  exact e

theorem moment_value (f : Seg) (r : J) :
    moment f r = (r:ℝ)^3 * mean (second (f.comp (zoom r))) := by
  rw [moment, stretch, second_zoom, map_smul, smul_eq_mul]
  ring

theorem equation (f : Seg) (r : J) :
    (r:ℝ) * K f r = 2 * ((r:ℝ)^2 * area f r - moment f r) := by
  rw [K_value, sub_mul, one_mul, map_sub, stretch, moment_value, second]
  ring

theorem area_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {u : Y → Seg} (h : AnalyticAt ℝ u x) (r : J) :
    AnalyticAt ℝ (fun y => area (u y) r) x := by
  simp_rw [stretch]
  have c : AnalyticAt ℝ (fun _ : Y => (r:ℝ)) x := analyticAt_const
  exact c.mul ((mean.analyticAt _).comp
    (((ContinuousMap.compCLM ℝ ℝ (zoom r)).analyticAt _).comp h))

theorem moment_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {u : Y → Seg} (h : AnalyticAt ℝ u x) (r : J) :
    AnalyticAt ℝ (fun y => moment (u y) r) x := by
  have c : AnalyticAt ℝ (fun _ : Y => coordR ^ 2) x := analyticAt_const
  exact area_at (c.mul h) r

theorem area_zero (f : Seg) : area f 0 = 0 := by simp [area]

theorem moment_zero (f : Seg) : moment f 0 = 0 := area_zero (second f)

theorem moment_zoom (f : Seg) (r : J) :
    moment f r = (r:ℝ)^3 * moment (f.comp (zoom r)) 1 := by
  rw [moment_value]
  rfl

end
end Three.TailKernel
