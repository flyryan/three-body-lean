import ExitTiltTestersFinal

/-! Constant directed impacts along the translated velocity line. -/
namespace Three.ExitTiltLine
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitTable ExitCycle ExitSpinPlane ExitSpinWeights ExitIsolated ExitLink ExitTiltAxis ExitTiltTests ExitTiltTesters
variable {m : Data} {v b q Y : Point} {s t δ g : ℝ}
  {i j l e f : Edge} {X Z : Edge → V ℝ} {x y z : V ℝ}
  {A B D T R : Edge → ℝ}


structure Frame (m : Data) (v q : Point) : Prop where
  signed : ∀ i,direct i (impact v i q)=alt m v i • J v i
  height : ∀ i,liftSq v q i=alt m v i^2

lemma line_frame (p : Scalene v) (m : Data) (s : ℝ) :
    Frame m v (ExitLine.line s v (offset m v 1)) := by
  constructor
  · intro i
    rw [unchanged p,incident p]
  intro i
  rw [free_lift p,ExitSpinPlane.sq p]

lemma Frame.regular (a : Frame m v q) (p : Scalene v) : ExitImpulse.regular v q := by
  intro i
  rw [a.height]
  exact sq_pos_of_ne_zero (live p m i)

lemma transverse (p : Scalene v) (a : Frame m v q) (i : Edge) :
    direct i (beta v q i)=(alt m v i)⁻¹ • J v i := by
  have n:=live p m i
  rw [beta,map_smul,a.height,a.signed,smul_smul]
  congr 1
  field_simp

end
end Three.ExitTiltLine
