import ExitTiltSumMass

/-! The mass factors give a symmetric kernel on the two edge slots. -/
namespace Three.ExitTiltSum
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def entry (m : Data) (v q : Point) (A B T : Edge → ℝ) (i j : Edge) :=
  ExitTiltSingle.response m v q A B T i ⋆₃ vec m v q j+
    ExitSlope.factor v i q*ExitSlope.factor v j q*(B i*A j)

lemma normal_entry (p : Scalene v) (q : Point) (A B : Edge → ℝ) (i j : Edge) :
    lift v B i ⋆₃ factorVec v q A j=ExitSlope.factor v j q*(B i*A j) := by
  rw [factorVec,dot_mul,ExitTiltTesters.normal p]

lemma sum_pair (p : Scalene v) (m : Data) (q : Point) (A B T : Edge → ℝ) (g : ℝ) (i : Edge) :
    -(ExitCycle.mass m i*ExitColumn.wt v g i)*
      row m v q (applyAll m v g (vec m v q)) (applyAll m v g (factorVec v q A)) A B T i =
    tri fun j=>ExitSpinWeights.kernel m v g i j*entry m v q A B T i j := by
  rw [row,edge_sum,edge_sum]
  simp only [tri,dot_add,dot_mul,normal_entry p,entry,ExitSpinWeights.kernel]
  ring

def total (m : Data) (v q : Point) (g : ℝ) (A B T : Edge → ℝ) :=
  tri fun i=>tri fun j=>ExitSpinWeights.kernel m v g i j*entry m v q A B T i j

theorem reduce (p : Scalene v) (a : ExitTiltLine.Frame m v q)
    (t : tri (planar m v A B T)=0) (r : tri B=0)
    {Z : Point} (c : ∀ i,cyc Z i=lift v A i) (g : ℝ) :
    probe m (planar m v A B T) (-(DU m v g q (ExitImpulse.U m v g q)))+
    probe m (lift v B) (ExitVertical.value m v g q Z)=total m v q g A B T := by
  rw [ExitVertical.value,dual_sum p a t r c,impulse p a,field m v q g c]
  exact congrArg tri (funext (sum_pair p m q A B T g))

end
end Three.ExitTiltSum
