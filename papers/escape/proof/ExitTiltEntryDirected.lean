import ExitTiltEntryScalar

/-! Geometry identifies the mixed dot product with its directed contribution. -/
namespace Three.ExitTiltEntry
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma side (p : Scalene v) (m : Data) (q : Point)
    (A B T : Edge → ℝ) (i j : Edge) :
    alt m v i*alt m v j*(ExitTiltSingle.response m v q A B T i ⋆₃ vec m v q j)=
      ExitPolar.side (alt m v i) (alt m v j) (ExitSpinPlane.dot v i j)
        (ExitSpinPlane.area v i j) (T i) (ExitTiltTests.diag v A B i)
          (basis v q i) (basis v q j) := by
  rw [ExitTiltSingle.response,mul_dot,add_dot,mul_dot,mul_dot,vec,dot_add,dot_add,
    dot_mul,dot_mul,dot_mul,dot_mul,ExitSpinPlane.side,turned p]
  exact scalar_side _ _ _ _ _ _ _ _ _ _ (live p m i) (live p m j)

end
end Three.ExitTiltEntry
