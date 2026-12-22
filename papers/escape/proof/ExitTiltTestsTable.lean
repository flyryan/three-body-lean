import ExitTiltAxisFinal

/-! Bilinear entries for the displacement and a normal test. -/
namespace Three.ExitTiltTests
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def mix (A B : Edge → ℝ) (i j : Edge) := A i*B j+A j*B i

def diag (v : Point) (A B : Edge → ℝ) (i : Edge) :=
  A i*B i/speed v i

def table (v : Point) (A B T : Edge → ℝ) : Test ℝ :=
  ⟨T,diag v A B,mix A B⟩

lemma normalized (p : Scalene v) (A B : Edge → ℝ) (i : Edge) :
    speed v i*diag v A B i=A i*B i := mul_div_cancel₀ _ (p.positive i).ne'

lemma comm (A B : Edge → ℝ) (i j : Edge) : mix A B i j=mix A B j i := add_comm _ _

lemma reference (p : Scalene v) (m : Data) (g : ℝ) (A B T : Edge → ℝ) :
    ExitEven.regular (chart m v g) (table v A B T) := by
  intro i
  refine ⟨live p m i,cross_dot_r _ _,?_⟩
  change mix A B i i=2*ExitSpinPlane.dot v i i*diag v A B i
  rw [ExitSpinPlane.square,mul_assoc,normalized p,mix,two_mul]

end
end Three.ExitTiltTests
