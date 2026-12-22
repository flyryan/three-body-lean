import RayFrameImpulse

/-! A fixed projection of the full correction in terms of three scalar edge readings. -/
namespace Three.RayFrame
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H : Edge → ℝ}

lemma correction (k : On e D H v q) (m : Data) (g : ℝ) (n : V ℝ)
    (x y : ℝ) (w Y : Point) :
    difference n x y (OpenRegular.field m v g (w,Y)) =
    -(tri fun i=> g*weight m x y i/D i^3 * (n ⋆₃ diff v w i Y)) := by
  simp only [OpenRegular.field,DU,tri,LinearMap.add_apply,LinearMap.comp_apply,
    map_neg,map_add,change k]

lemma zero (k : On e D H v q) (m : Data) (g : ℝ) (h : n ⋆₃ e=0) (i : Edge) :
    n ⋆₃ edgeAt (U m v g q) i=0 := by
  change pos n (U m v g q) i=0
  rw [edge_U k]
  have z (j : Edge) : n ⋆₃ piece v q j=0 := by rw [(k j).value,dot_mul,h,mul_zero]
  simp only [tri,z,mul_zero,add_zero]

end
end Three.RayFrame
