import ExitTiltReadCollect

/-! The six polynomial entries give the original nine ordered contributions. -/
namespace Three.ExitTiltRead
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters ExitTiltLine ExitTiltSingle ExitTiltSum ExitTiltEntry
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


theorem total_eq (p : Scalene v) (m : Data) (g s : ℝ)
    (A B T : Edge → ℝ) (a : e≠l) (b : f≠l) (c : f≠e) :
    atTime v (offset m v 1) s
      ((ExitSpinWeights.chart m v g).read (ExitTiltTests.table v A B T) l e f)=
    ExitTiltSum.total m v (ExitLine.line s v (offset m v 1)) g A B T := by
  rw [Diagram.read,map_add,map_add,map_add,map_add,map_add]
  exact nine a b c (ExitSpinWeights.kernel m v g)
    (ExitTiltSum.entry m v (ExitLine.line s v (offset m v 1)) A B T)
    (ExitSpinWeights.symm m v g)
    (fun i j=>atTime v (offset m v 1) s
      ((ExitSpinWeights.chart m v g).entry (ExitTiltTests.table v A B T) i j))
    (eval p m g s A B T)

end
end Three.ExitTiltRead
