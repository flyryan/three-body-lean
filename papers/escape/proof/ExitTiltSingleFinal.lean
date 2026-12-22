import ExitTiltSingleBalance

/-! A single arbitrary increment seen by the planar companion and the normal test. -/
namespace Three.ExitTiltSingle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


theorem combined (p : Scalene v) (a : ExitTiltLine.Frame m v q) (Y : Point)
    (A B T : Edge → ℝ) (i : Edge) :
    planar m v A B T i ⋆₃ direct i (diff v q i Y) +
      (A i*B i)*ExitSlope.slope v i q Y =
      response m v q A B T i ⋆₃ cyc Y i := by
  rw [planar,ExitTiltTesters.pair,add_dot,mul_dot,mul_dot,ExitTiltTesters.ratio,
    first p a,second p a,ExitSlope.value p (a.regular p),a.height,
    response,mul_dot,add_dot,mul_dot,mul_dot,scalar p,lateral_scalar p a,
    ←normalized p A B i]
  exact cancel _ _ _ _ _ _ _ _ _ (live p m i)

end
end Three.ExitTiltSingle
