import ExitTiltSingleParts

/-! The compensating lateral coefficient removes the two tilt terms. -/
namespace Three.ExitTiltSingle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma cancel (d T u x I C R t r : ℝ) (h : d≠0) :
    (u*(r*(-(T*C)-R)*I)+
      (-2*x/d)*(t*((d^2)⁻¹*(I*R/d-(2*R)*(d⁻¹*I)))+
        r*(T*R-d^2*C)*(d⁻¹*I)))+
      (I*x)*(r*(T*R*(d^2)⁻¹-C)-2*R*t*((d^2)⁻¹)^2)=
    r*((x-T*u)*(I*C)+((-u*d^2-T*x)/d)*(I*R/d)) := by
  field_simp
  ring

def response (m : Data) (v q : Point) (A B T : Edge → ℝ) (i : Edge) :=
  (size v q i)⁻¹^3 •
    ((ExitTiltTests.diag v A B i-center v q i*T i) • cyc v i+
    ((-T i*alt m v i^2-center v q i*ExitTiltTests.diag v A B i)/alt m v i) • J v i)

end
end Three.ExitTiltSingle
