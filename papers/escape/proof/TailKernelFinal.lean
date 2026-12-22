import TailKernelVector

/-! Uniform contraction to the endpoint and evaluation of first variations. -/
namespace Three.TailKernel
noncomputable section
open PathForce RealPhase Filter Topology Set MeasureTheory

theorem shrink_zero (f : Path) (e : view f 0 = 0) : shrink f 0 = 0 := by
  funext i
  ext r
  change f i (0*r)=0
  rw [zero_mul]
  exact congrFun e i

theorem shrink_cont (f : Path) : Continuous (shrink f) :=
  continuous_pi fun i => (nested (f i)).continuous

theorem shrink_limit (f : Path) (e : view f 0 = 0) :
    Tendsto (shrink f) (𝓝 0) (𝓝 0) := by
  rw [←shrink_zero f e]
  exact (shrink_cont f).continuousAt

def evalP (r : J) : Seg →L[ℝ] ℝ :=
  (r:ℝ) • mean.comp (ContinuousMap.compCLM ℝ ℝ (zoom r))

theorem evalP_eq (r : J) (f : Seg) : evalP r f = area f r := (stretch f r).symm

def evalM (r : J) : Seg →L[ℝ] ℝ :=
  (evalP r).comp (ContinuousLinearMap.mul ℝ Seg (coordR ^ 2))

theorem evalM_eq (r : J) (f : Seg) : evalM r f = moment f r := evalP_eq r (second f)

theorem varyP {f : ℝ → Path} {df : Path} {t : ℝ} (h : HasDerivAt f df t) (r : J) :
    HasDerivAt (fun s => P (f s) r) (P df r) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have w := (evalP r).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)
  simpa only [Function.comp_def, evalP_eq, P] using w

theorem varyM {f : ℝ → Path} {df : Path} {t : ℝ} (h : HasDerivAt f df t) (r : J) :
    HasDerivAt (fun s => M (f s) r) (M df r) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have w := (evalM r).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp h i)
  simpa only [Function.comp_def, evalM_eq, M] using w

end
end Three.TailKernel
