import RayVisibilityDerivative

/-! A nonzero transverse component is detected for every sufficiently late forward clock. -/
namespace Three.RayVisibility
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass RayTest
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} {P Q K : ℝ}

theorem visible (r : FrameData v q e x y a u c) (m : Data) (hg : g≠0) (h : n ⋆₃ e=0)
    (k : RayFrame.pos n b .x ≠ 0 ∨ RayFrame.pos n b .y ≠ 0) :
    ∀ᶠ s : ℝ in atTop, difference n x y (DU m v g (ExitLine.line s v q) b) ≠ 0 := by
  have l:=read_poles r.clock (first_two m r.left r.right hg k)
    (dbl m x y g (RayFrame.pos n b) .z)
  filter_upwards [l,late a u c] with t j i
  obtain ⟨i₁,i₂,i₃⟩:=i
  rw [evaluate (r.sites i₁ i₂ i₃) m g h]
  exact j

end
end Three.RayVisibility
