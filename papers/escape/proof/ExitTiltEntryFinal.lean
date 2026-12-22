import ExitTiltEntryNormal

/-! Both orientations add to the exact table form, also for a self-interaction. -/
namespace Three.ExitTiltEntry
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


theorem symmetric (p : Scalene v) (a : ExitTiltLine.Frame m v q) (A B T : Edge → ℝ) (i j : Edge) :
    alt m v i*alt m v j*
      (ExitTiltSum.entry m v q A B T i j+ExitTiltSum.entry m v q A B T j i)=
    ExitPolar.pair (alt m v i) (alt m v j)
      (ExitSpinPlane.dot v i j) (ExitSpinPlane.area v i j) (T i) (T j)
      (ExitTiltTests.diag v A B i) (ExitTiltTests.diag v A B j)
      (ExitTiltTests.mix A B i j/(alt m v i*alt m v j)) (basis v q i) (basis v q j) := by
  have r:=side p m q A B T j i
  have c : ExitSpinPlane.dot v j i=ExitSpinPlane.dot v i j:=dot_comm _ _
  rw [mul_comm (alt m v j),c,ExitSpinPlane.anti v i j] at r
  rw [ExitPolar.pair,←side p,←r,←mixed p a,ExitTiltSum.entry,ExitTiltSum.entry]
  ring

end
end Three.ExitTiltEntry
