import RayFrameData

/-! Resolve the mass coefficients on each edge, with the chosen orientation of the third edge. -/
namespace Three.RayFrame
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H : Edge → ℝ}

lemma edge_act (k : On e D H v q) (m : Data) (g : ℝ) (i j : Edge) (w : V ℝ) :
    edgeAt (act m v g j w) i = (g*entries m i j/D j^3) • w := by
  rw [ExitColumn.edge,ExitColumn.wt,invCube,(k j).length,entries]
  congr 1
  rw [inv_pow]
  ring

lemma edge_U (k : On e D H v q) (m : Data) (g : ℝ) (i : Edge) (n : V ℝ) :
    pos n (U m v g q) i =
      tri fun j=>g*entries m i j/D j^3 * (n ⋆₃ piece v q j) := by
  simp only [pos,OpenImpulse.U,tri,PathForce.edge_add,edge_act k,dot_add,dot_mul]

lemma edge_DU (k : On e D H v q) (m : Data) (g : ℝ) (i : Edge) (n : V ℝ) (b : Point) :
    pos n (DU m v g q b) i =
      tri fun j=>g*entries m i j/D j^3 * (n ⋆₃ diff v q j b) := by
  simp only [pos,DU,tri,LinearMap.add_apply,LinearMap.comp_apply,PathForce.edge_add,
    edge_act k,dot_add,dot_mul]

lemma change (k : On e D H v q) (m : Data) (g : ℝ) (n : V ℝ) (x y : ℝ) (j : Edge) (w : V ℝ) :
    difference n x y (act m v g j w) =
    g*weight m x y j/D j^3 * (n ⋆₃ w) := by
  rw [apply_difference,edge_act k,edge_act k,dot_mul,dot_mul,weight]
  ring

end
end Three.RayFrame
