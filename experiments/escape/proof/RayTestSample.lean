import RayTestGeometry

/-! A large positive clock gives three simultaneous radial sites. -/
namespace Three.RayTest
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} 

lemma FrameData.sites (r : FrameData v q e x y a u c)
    (ha : 0<s+a) (hu : 0<s+u) (hc : 0<s+c) :
    RayFrame.On e (gaps x y) (times a u c s) v (ExitLine.line s v q) := by
  intro i
  refine ⟨r.unit,r.gap i,?_,r.edge i,?_⟩
  · cases i
    · exact ha
    · exact hu
    · exact hc
  · rw [ExitLine.line,PathForce.edge_add,PathForce.edge_smul,r.off,←add_smul]
    cases i <;> rfl

lemma late (a u c : ℝ) :
    ∀ᶠ s : ℝ in atTop, 0<s+a ∧ 0<s+u ∧ 0<s+c := by
  filter_upwards [eventually_gt_atTop (-a),eventually_gt_atTop (-u),eventually_gt_atTop (-c)]
    with s i j k
  exact ⟨by linarith,by linarith,by linarith⟩

end
end Three.RayTest
