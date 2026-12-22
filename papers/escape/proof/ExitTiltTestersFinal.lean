import ExitTiltTestersCompanion

/-! An arbitrary normal test admits a planar companion with fixed lateral coefficients. -/
namespace Three.ExitTiltTesters
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests 
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def ratio (m : Data) (v : Point) (A B : Edge → ℝ) (i : Edge) :=
  -2*ExitTiltTests.diag v A B i / alt m v i

def planar (m : Data) (v : Point) (A B T : Edge → ℝ) :=
  pair v T (ratio m v A B)

theorem choice (p : Scalene v) (m : Data) (A B : Edge → ℝ) (t : tri B=0) :
    ∃ T : Edge → ℝ, tri (planar m v A B T)=0 ∧ tri (lift v B)=0 := by
  obtain ⟨T,k⟩:=companion p (ratio m v A B)
  exact ⟨T,k,by rw [tri_lift,t,zero_smul]⟩

theorem normal (p : Scalene v) (A B : Edge → ℝ) (i j : Edge) :
    lift v B i ⋆₃ lift v A j=B i*A j := by
  rw [lift,lift,mul_dot,dot_mul,ExitSpinPlane.unit p,mul_one]

end
end Three.ExitTiltTesters
