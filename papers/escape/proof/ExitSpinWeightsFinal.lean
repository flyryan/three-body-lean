import ExitSpinWeightsOpposite

/-! The clock and the three nonzero off-diagonal weights. -/
namespace Three.ExitSpinWeights
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}


lemma heights (p : Scalene v) (m : Data) (g : ℝ) :
    (chart m v g).heights=liftSq v (offset m v 1) :=
  funext fun i=>(ExitSpinPlane.sq p m i).symm

theorem edges (p : Scalene v) (m : Data) (a : g≠0)
    (o : isolated l (center v (offset m v 1))) (r : e≠l) (t : f≠l) (c : f≠e) :
    ExitIsolated.ThreeEdges (chart m v g) l e f :=
  ⟨r,t,c,o,live p m,nonzero p m a c.symm,nonzero p m a r,nonzero p m a t⟩

end
end Three.ExitSpinWeights
