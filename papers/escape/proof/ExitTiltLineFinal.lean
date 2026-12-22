import ExitTiltLinePairing

/-! Two basic vectors for the planar impulse and its normal derivative. -/
namespace Three.ExitTiltLine
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


def vec (m : Data) (v q : Point) (i : Edge) :=
  (size v q i)⁻¹ • cyc v i+(tilt v q i/alt m v i) • J v i

lemma directed (p : Scalene v) (a : Frame m v q) (i : Edge) :
    direct i (piece v q i)=vec m v q i := by
  rw [piece,map_add,map_smul,map_smul,transverse p a,smul_smul,vec,div_eq_mul_inv]
  rfl

theorem impulse (p : Scalene v) (a : Frame m v q) (g : ℝ) :
    ExitImpulse.U m v g q=applyAll m v g (vec m v q) := by
  rw [←funext (directed p a),undo];rfl

lemma factor (a : Frame m v q) (i : Edge) :
    ExitSlope.factor v i q=tilt v q i/alt m v i^2 := by rw [ExitSlope.factor,a.height]

end
end Three.ExitTiltLine
