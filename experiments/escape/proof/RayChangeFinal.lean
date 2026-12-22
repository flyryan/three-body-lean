import RayChangeValues

/-! Transverse differentiation of the projected field along any differentiable curve. -/
namespace Three.RayChange
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle OpenImpulse Filter Topology RayPiece RayDifferential RayFrame RayForce
variable {m : Data} {v q b w Y : Point} {i j : Edge} {s t x y d T g : ℝ} {e n : V ℝ} {X : ℝ → Point} {D H p : Edge → ℝ} 

theorem derivative (k : RayFrame.On e D H v (X t))
    (u : HasDerivAt X b t) (m : Data) (g x y : ℝ) (h : n ⋆₃ e=0) :
    HasDerivAt (fun r=>measured m v g n x y (X r))
      (-g^2*across m D H (RayFrame.pos n b) x y) t := by
  have w (i : Edge):=(cross_term k u m g i h).const_mul (g*weight m x y i/D i^3)
  have r:=(((w .x).fun_add (w .y)).fun_add (w .z)).neg
  simp only [measured,correction k,tri]
  convert r using 1
  unfold across tri
  ring

theorem directional (k : RayFrame.On e D H v q) (m : Data) (g x y : ℝ)
    (h : n ⋆₃ e=0) (b : Point) :
    HasDerivAt (fun r : ℝ=>measured m v g n x y (q+r • b))
      (-g^2*across m D H (RayFrame.pos n b) x y) 0 := by
  have u : HasDerivAt (fun r : ℝ=>q+r • b) b 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add q
  exact derivative (by simpa using k) u m g x y h

end
end Three.RayChange
