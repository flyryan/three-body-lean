import ExitParametersFinal

/-! The first nonzero possible coefficient of the velocity remainder. -/
namespace Three.ExitResponse
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}


def C (m : Data) (g : ℝ) (v b q : Point) (h : Params → Track) (s : ℝ) :=
  deriv (fun t=>ExitFamily.gap m g v b q h t s) 0

lemma subtract {f h : ℝ→Point} (d : AnalyticAt ℝ f 0) (a : AnalyticAt ℝ h 0)
    (u : Point → Point) (y : AnalyticAt ℝ u (h 0)) :
    AnalyticAt ℝ (fun t=> f t-u (h t)) 0 :=
  d.sub (y.comp a)

lemma analytic_gap (p : Scalene v) (e : 1<s)
    (c : TailChart.Branch m v q h) (r : ExitImpulse.regular v (ExitLine.line s v q))
    (g : ℝ) (b : Point) :
    AnalyticAt ℝ (fun t=>ExitFamily.gap m g v b q h t s) 0 := by
  have j : ExitImpulse.regular v (X m g v b q h 0 s):=by rwa [X_zero]
  exact subtract (rate_an c g b e) (position_an c g b e)
    (ExitImpulse.U m v g) (ExitSmooth.smooth p j m g)

set_option maxHeartbeats 640000 in
theorem limit (p : Scalene v) (d : δ≠0) (c : TailChart.Branch m v (offset m v δ) h)
    (g : ℝ) (b : Point) :
    ∀ᶠ s in atTop, Tendsto (fun t=>divided m g v b (offset m v δ) h t s)
      (𝓝[>] (0:ℝ)) (𝓝 (C m g v b (offset m v δ) h s)) := by
  filter_upwards [ExitFamily.base p d c g b,eventually_gt_atTop (1:ℝ)] with s a e
  have z:=(analytic_gap p e c (regular_line p m d s) g b).differentiableAt.hasDerivAt
  have y:=z.tendsto_slope_zero_right
  simp only [zero_add,a.1,sub_zero] at y
  exact y

end
end Three.ExitResponse
