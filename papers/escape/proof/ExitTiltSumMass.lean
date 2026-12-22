import ExitTiltSumPair

/-! Summing the two force terms against closed probes. -/
namespace Three.ExitTiltSum
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


lemma fold (X Y Z : Edge → ℝ) (h : ∀ i,-X i+ -Y i=Z i) :
    -tri X+ -tri Y=tri Z := by
  simp only [tri,←h]
  ring

lemma weighted (a b c d w : ℝ) (h : b+c=d) :
    -(a*w*b)+ -(a*w*c)= -(a*w)*d := by rw [←h]; ring

theorem dual_sum (p : Scalene v) (a : ExitTiltLine.Frame m v q)
    (t : tri (planar m v A B T)=0) (r : tri B=0)
    {Z : Point} (c : ∀ i,cyc Z i=lift v A i) (Y W : Point) (g : ℝ) :
    probe m (planar m v A B T) (-(DU m v g q Y))+
    probe m (lift v B) (ExitMix.mix m v g q Y Z W)=
    tri fun i=> -(ExitCycle.mass m i*ExitColumn.wt v g i)*row m v q Y W A B T i := by
  have s : tri (lift v B)=0 := by rw [tri_lift,r,zero_smul]
  rw [ExitImpulse.value,ExitMix.mix,←undo,←undo,map_neg,map_neg,dual m v g t,dual m v g s]
  apply fold
  intro i
  exact weighted _ _ _ _ _ (combined p a c Y W B T i)

end
end Three.ExitTiltSum
