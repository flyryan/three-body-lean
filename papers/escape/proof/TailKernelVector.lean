import TailKernelMoment

/-! Coordinatewise integration of the two relative vectors. -/
namespace Three.TailKernel
noncomputable section
open PathForce RealPhase Filter Topology Set MeasureTheory

abbrev Path := Band J
def P (f : Path) (r : ℝ) : Point := fun i => area (f i) r
def M (f : Path) (r : ℝ) : Point := fun i => moment (f i) r
def L (f : Path) : Path := fun i => K (f i)
def shrink (f : Path) (s : J) : Path := fun i => (f i).comp (zoom s)

theorem P_rate (f : Path) (r : J) : HasDerivAt (P f) (view f r) (r:ℝ) := by
  apply hasDerivAt_pi.mpr
  intro i
  have h := rate (f i) r
  rw [clip_coe] at h
  exact h

theorem M_rate (f : Path) (r : J) :
    HasDerivAt (M f) ((r:ℝ)^2 • view f r) (r:ℝ) :=
  hasDerivAt_pi.mpr fun i => moment_rate (f i) r

theorem L_equation (f : Path) (r : J) :
    (r:ℝ) • view (L f) r = (2:ℝ) • ((r:ℝ)^2 • P f r - M f r) :=
  funext fun i => equation (f i) r

theorem view_shrink (f : Path) (s r : J) : view (shrink f s) r = view f (s*r) := rfl

theorem view_smul (f : Path) (s : J) (c : ℝ) : view (c • f) s = c • view f s := rfl

theorem view_add (f g : Path) (s : J) : view (f+g) s = view f s + view g s := rfl

theorem L_zoom (f : Path) (s r : J) :
    view (L f) (s*r) = (s:ℝ)^2 • view (L (shrink f s)) r :=
  funext fun i => K_zoom (f i) s r

theorem M_zoom (f : Path) (s : J) :
    M f s = (s:ℝ)^3 • M (shrink f s) 1 := funext fun i => moment_zoom (f i) s

theorem L_smul (f : Path) (c : ℝ) : L (c • f) = c • L f :=
  funext fun i => K_smul (f i) c

theorem M_smul (f : Path) (t : ℝ) (c : ℝ) : M (c • f) t = c • M f t := by
  funext i
  simp only [M,moment,second,Pi.smul_apply,mul_smul_comm,area,
    ContinuousMap.smul_apply,smul_eq_mul,intervalIntegral.integral_const_mul]

theorem L_zero (f : Path) : view (L f) 0 = 0 := funext fun i => K_zero (f i)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Y} {u : Y → Path}

theorem P_at (h : AnalyticAt ℝ u x) (r : J) :
    AnalyticAt ℝ (fun y => P (u y) r) x := build (fun i => area_at (coord h i) r)

theorem M_at (h : AnalyticAt ℝ u x) (r : J) :
    AnalyticAt ℝ (fun y => M (u y) r) x := build (fun i => moment_at (coord h i) r)

theorem L_at (h : AnalyticAt ℝ u x) :
    AnalyticAt ℝ (fun y => L (u y)) x := build (fun i => K_at (coord h i))

end
end Three.TailKernel
