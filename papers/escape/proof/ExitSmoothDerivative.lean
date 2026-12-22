import ExitSmoothSingle

/-! Compute the continuous linear derivative from its restrictions to lines. -/
namespace Three.ExitSmooth
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v q y : Point} {m : Data} {g : ℝ} {i : Edge}


theorem smooth (p : Scalene v) (e : ExitImpulse.regular v q) (m : Data) (g : ℝ) :
    AnalyticAt ℝ (ExitImpulse.U m v g) q := by
  have d (i : Edge) : AnalyticAt ℝ (fun z=>act m v g i (piece v z i)) q :=
    ((act m v g i).toContinuousLinearMap.analyticAt _).comp (piece_an p e i)
  exact ((d .x).add (d .y)).add (d .z)

theorem diff (p : Scalene v) (e : ExitImpulse.regular v q) (m : Data) (g : ℝ) (y : Point) :
    fderiv ℝ (ExitImpulse.U m v g) q y = DU m v g q y := by
  let f:=fun t:ℝ=>q+t • y
  have r : HasDerivAt f y 0 := by
    simpa [f] using ((hasDerivAt_id' (0:ℝ)).smul_const y).const_add q
  have n : f 0=q := by simp [f]
  have u : ExitImpulse.regular v (f 0) := n.symm ▸ e
  have a:=(smooth p u m g).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 r
  have w:=a.unique (ExitImpulse.derivative p r u m g)
  rwa [n] at w

end
end Three.ExitSmooth
