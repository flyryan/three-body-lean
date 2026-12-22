import ExitPlaneWeights

/-! Two independent directions in the three squared lengths. -/
namespace Three.ExitPlane
noncomputable section
open RealPhase ImpulseGeometry ImpulseSieve 
variable {q v w : Point} {m : Data} {δ h t : ℝ} {i j : Edge}


theorem Scalene.skew (p : Scalene v) (m : Data) (d : δ≠0) (i : Edge) :
    edgeAt v i ×₃ edgeAt (offset m v δ) i ≠ 0 := by
  rw [offset,PathForce.edge_smul,cross_scaled,relative_torque]
  exact smul_ne_zero d (smul_ne_zero (p.turn m i) p.open_area)

theorem Scalene.independent (p : Scalene v) (m : Data) (d : δ≠0) (h : ℝ) :
    ¬∀ i,slope v (offset m v δ) i=h*speed v i := by
  intro e
  apply p.nonzero m d .x
  simp only [link,vol,weigh,blade,e]
  ring

theorem Scalene.detect (p : Scalene v) (m : Data) (d : δ≠0) (i : Edge) :
    vol (speed v) (slope v (offset m v δ)) (col m v v i) ≠ 0 ∧
    edgeAt v i ×₃ edgeAt (offset m v δ) i ≠ 0 :=
  ⟨p.nonzero m d i,p.skew m d i⟩

end
end Three.ExitPlane
