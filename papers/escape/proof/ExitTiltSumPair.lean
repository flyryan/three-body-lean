import ExitTiltSingleFinal

/-! The contribution of one directed velocity and one normal component. -/
namespace Three.ExitTiltSum
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def factorVec (v q : Point) (A : Edge → ℝ) (i : Edge) :=
  ExitSlope.factor v i q • lift v A i

lemma field (m : Data) (v q : Point) (g : ℝ) {Z : Point}
    (c : ∀ i,cyc Z i=lift v A i) :
    ExitNormalField.field m v g q Z=applyAll m v g (factorVec v q A) := by
  rw [ExitNormalField.field,←undo]
  have e (i : Edge) : direct i (tilt v q i • ((liftSq v q i)⁻¹ • edgeAt Z i))=factorVec v q A i := by
    rw [map_smul,map_smul,smul_smul,factorVec,←c,ExitSlope.factor,div_eq_mul_inv];rfl
  rw [funext e]

def row (m : Data) (v q Y W : Point) (A B T : Edge → ℝ) (i : Edge) :=
  ExitTiltSingle.response m v q A B T i ⋆₃ cyc Y i+
    ExitSlope.factor v i q*(lift v B i ⋆₃ cyc W i)

lemma combined (p : Scalene v) (a : ExitTiltLine.Frame m v q) {Z : Point}
    (c : ∀ i,cyc Z i=lift v A i) (Y W : Point) (B T : Edge → ℝ) (i : Edge) :
    planar m v A B T i ⋆₃ direct i (diff v q i Y)+
      lift v B i ⋆₃ direct i (ExitMix.term v q Y i Z W)=row m v q Y W A B T i := by
  rw [ExitMix.term,map_add,map_smul,map_smul,dot_add,dot_mul,dot_mul]
  change _+(ExitSlope.factor v i q*(lift v B i ⋆₃ cyc W i)+
    ExitSlope.slope v i q Y*(lift v B i ⋆₃ cyc Z i))=_
  rw [c,ExitTiltTesters.normal p,row,←ExitTiltSingle.combined p a]
  ring

end
end Three.ExitTiltSum
