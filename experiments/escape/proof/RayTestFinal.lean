import RayTestSample

/-! The transverse equations and longitudinal obstruction directly for the projected field. -/
namespace Three.RayTest
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce RayChange RayMass 
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} {a u c : ℝ} {f : ℝ → ℝ} 

theorem normal (r : FrameData v q e x y a u c) (b : Point) (h : n ⋆₃ e=0) (hg : g≠0)
    (w : OpenTest.primitive f) (z : ∀ᶠ s in atTop, HasDerivAt (fun t : ℝ=>
      measured m v g n x y (ExitLine.line s v q+t • b)) (f s) 0) :
    StraightRows.Rows (RayMass.A m x y) (RayMass.B m x y) x y
      (RayFrame.pos n b .x) (RayFrame.pos n b .y) := by
  let p:=RayFrame.pos n b
  apply PoleEquations.rows (u:=selfN m x y p .x) (v:=selfN m x y p .y)
    (w:=selfN m x y p .z) r.clock (neg_ne_zero.mpr (pow_ne_zero 2 hg)) w
  filter_upwards [late a u c,z] with s posT zd
  obtain ⟨i,j,l⟩:=posT
  have k:=zd.unique (directional (r.sites i j l) m g x y h b)
  rw [k,all_normal m r.left r.right i j l _ (RayFrame.last n b)]

theorem line (r : FrameData v q e x y a u c) (hg : g≠0) (w : OpenTest.primitive f)
    (z : ∀ᶠ s in atTop, f s=measured m v g e x y (ExitLine.line s v q)) : False := by
  obtain ⟨a₀,b₀⟩:=RayMass.positive m r.left r.right
  apply PoleEquations.impossible (u:=selfL m x y .x) (v:=selfL m x y .y)
    (w:=selfL m x y .z) r.clock (pow_ne_zero 2 hg) a₀ b₀ w
  filter_upwards [late a u c,z] with s posT zd
  obtain ⟨i,j,l⟩:=posT
  rw [zd,RayChange.value (r.sites i j l),all_line m r.left r.right i j l]

end
end Three.RayTest
