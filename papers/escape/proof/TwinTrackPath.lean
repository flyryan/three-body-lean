import MixedSampleFinal

/-! The difference of two intercepts has zero component in the coupling coordinate. -/
namespace Three.TwinTrack
noncomputable section
open RealPhase Filter Topology ExitPlane ImpulseSieve TailKernel TailChart TailFlight LaunchChart OpenBox OpenImpulse OpenPortal SampleWindow ExitFlight ExitExchange
variable {m : Data} {v x q b y z : Point} {g d s t : ℝ} {Q Z P R : ℝ → Point}
  {H : Track} {h : Params → Track} {J : Ideal Phase} {n : V ℝ} {α : Type} {l : Filter α} {u τ : α → ℝ} {k : ℝ}


def family (m : Data) (v : Point) (h : Params → Track) (p : Params) :=
  TailChart.R m v (h p)

def tangent (m : Data) (v b q : Point) (h : Params → Track) : Track :=
  fderiv ℝ (family m v h) (0,v,q) (0,0,b)

lemma smooth (c : TailChart.Branch m v q h) :
    AnalyticAt ℝ (family m v h) (0,v,q) := by
  have a : AnalyticAt ℝ (fun _ : Params => v) (0,v,q) := analyticAt_const
  have r : Sol m 0 v q (h (0,v,q)) := c.solutions.self_of_nhds
  exact TailChart.R_an m a c.analytic r.away r.safe

lemma path (k : ℝ) (v b q : Point) : Tendsto (inputs k v b q) towards (𝓝 (0,v,q)) := by
  have a := (ExitFlight.regular k v b q).continuousAt.tendsto.comp vanishes
  rw [at_zero] at a
  exact a

lemma direction (k : ℝ) (v b q : Point) :
    Tendsto (fun t => t⁻¹ • (inputs k v b q t-inputs k v 0 q t)) towards (𝓝 (0,0,b)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with t j
  have w : inputs k v b q t - inputs k v 0 q t = t • ((0,0,b) : Params) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change k*t-k*t=t • (0:ℝ)
      rw [sub_self,smul_zero]
    · change v-v=t • (0:Point)
      rw [sub_self,smul_zero]
    change q+t • b-(q+t • (0:Point))=t • b
    rw [smul_zero,add_zero,add_sub_cancel_left]
  rw [w,inv_smul_smul₀ (show 0<t from j).ne']

theorem compare (c : TailChart.Branch m v q h) (k : ℝ) (b : Point) :
    Tendsto (fun t => t⁻¹ • (family m v h (inputs k v b q t) -
      family m v h (inputs k v 0 q t))) towards (𝓝 (tangent m v b q h)) :=
  ExitDifferential.moving (smooth c).hasStrictFDerivAt (path k v b q) (path k v 0 q)
    (direction k v b q)

end
end Three.TwinTrack
