import OpenMismatchOffsets

/-! Compute the two observed derivatives before adding their residues. -/
namespace Three.OpenMismatch
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial OpenBend
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


def term (m : Data) (v q : Point) (g : ℝ) (i j : Edge) :=
  linear v (act m v g i (bend v q i (drive m v g j)))

lemma read_x (p : Apart v) (m : Data) (g : ℝ) (q : Point) :
    term m v q g .x .y =
      ExitColumn.wt v g .x * m.m₁ * (edgeAt v .y ⋆₃ bend v q .x (drive m v g .y)) := by
  let z := bend v q .x (drive m v g .y)
  change SampleWindow.difference v (act m v g .x z) = _
  simp only [SampleWindow.difference,cov,ExitColumn.edge,dot_mul,z,perp_bend p,
    coupling,Data.rightMass,neg_neg]
  ring

lemma read_y (p : Apart v) (m : Data) (g : ℝ) (q : Point) (h : balance v = 0) :
    term m v q g .y .x =
      -(ExitColumn.wt v g .x * m.m₃) * (edgeAt v .x ⋆₃ bend v q .y (drive m v g .x)) := by
  let z := bend v q .y (drive m v g .x)
  change SampleWindow.difference v (act m v g .y z) = _
  simp only [SampleWindow.difference,cov,ExitColumn.edge,dot_mul,z,perp_bend p,
    coupling,Data.leftMass,ExitColumn.wt,OpenEqual.weights h,neg_neg]
  ring

end
end Three.OpenMismatch
