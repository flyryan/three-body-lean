import ExitDifferentialSecant

/-! The first two coefficients after the constant term of an analytic path. -/
namespace Three.ExitDifferential
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight ExitFamily ExitExchange ExitParameters ExitResponse Asymptotics
variable {v b q : Point} {m : Data} {s t δ g : ℝ} {H : Track}
  {h : Params → Track} {G D : ℝ → Point}
  {α : Type} {l : Filter α} {u t₀ : α → ℝ}


def second {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :=
  deriv (dslope f 0) 0

theorem extract {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (p : AnalyticAt ℝ f 0) (d : f 0=0) :
    Tendsto (fun t:ℝ=>t⁻¹ • (t⁻¹ • f t-deriv f 0)) (𝓝[>] 0) (𝓝 (second f)) := by
  have c := (p.dslope 0).differentiableAt.hasDerivAt.tendsto_slope_zero_right
  apply c.congr'
  filter_upwards [self_mem_nhdsWithin] with t h
  have j : 0<t:=h
  rw [zero_add,dslope_same,dslope_of_ne _ j.ne',slope_def_module,sub_zero,d,sub_zero]

end
end Three.ExitDifferential
