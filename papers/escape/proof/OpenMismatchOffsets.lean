import OpenBendFinal

/-! Each Newtonian shift is an axial term plus a multiple of the other velocity. -/
namespace Three.OpenMismatch
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse OpenDirection Filter Topology OpenBarrier OpenReading OpenRadial OpenBend
variable {v q w Y : Point} {m : Data} {i j : Edge} {s t d g δ : ℝ} {x y z : V ℝ}


lemma forward (m : Data) (δ : ℝ) (h : balance v = 0) :
    edgeAt (offset m v δ) .x =
      (OpenEqual.drift m v δ + m.m₃*OpenEqual.spread v δ) • edgeAt v .x
      + (m.m₃*OpenEqual.spread v δ) • edgeAt v .y := by
  rw [OpenEqual.left m δ h,at_z,smul_add,add_smul,add_assoc]

lemma reverse (m : Data) (δ : ℝ) (h : balance v = 0) :
    edgeAt (offset m v δ) .y =
      (OpenEqual.drift m v δ + m.m₁*OpenEqual.spread v δ) • edgeAt v .y
      + (m.m₁*OpenEqual.spread v δ) • edgeAt v .x := by
  rw [OpenEqual.right m δ h,at_z,smul_add,add_smul,add_assoc,add_comm (_ • edgeAt v .x)]

lemma push_x (m : Data) (g : ℝ) (h : balance v = 0) :
    edgeAt (drive m v g .y) .x = (-(ExitColumn.wt v g .x * m.m₃)) • edgeAt v .y := by
  simp only [drive,ExitColumn.edge,ExitColumn.wt,OpenEqual.weights h,coupling,Data.leftMass,neg_neg]

lemma push_y (m : Data) (g : ℝ) (v : Point) :
    edgeAt (drive m v g .x) .y = (-(ExitColumn.wt v g .x * m.m₁)) • edgeAt v .x := by
  simp only [drive,ExitColumn.edge,coupling,Data.rightMass,neg_neg]

end
end Three.OpenMismatch
