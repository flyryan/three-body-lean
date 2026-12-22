import ExitSmoothDerivative

/-! The derivative of the force remainder as a function of position and the first velocity correction. -/
namespace Three.ExitSmooth
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse ExitDirection Filter Topology PathForce TailKernel TailChart TailFlight ExitFlight 
variable {v q y : Point} {m : Data} {g : ℝ} {i : Edge}


def field (m : Data) (v : Point) (g : ℝ) (Y : Point × Point) :=
  -(DU m v g Y.1 Y.2)

theorem strict (p : Scalene v) (e : ExitImpulse.regular v q)
    (m : Data) (g : ℝ) (y : Point) :
    HasStrictFDerivAt (field m v g) (fderiv ℝ (field m v g) (q,y)) (q,y) := by
  have a : AnalyticAt ℝ (fun z:Point × Point=>fderiv ℝ (ExitImpulse.U m v g) z.1) (q,y) :=
    (smooth p e m g).fderiv.comp analyticAt_fst
  have u : AnalyticAt ℝ (fun z:Point × Point=>z.2) (q,y) := analyticAt_snd
  have j:= (a.hasStrictFDerivAt.clm_apply u.hasStrictFDerivAt).neg
  have r:=j.congr_of_eventuallyEq (f₁:=field m v g) (by
    filter_upwards [continuousAt_fst.eventually (stable p e)] with z b
    exact congrArg Neg.neg (diff p b m g z.2))
  exact r.congr_fderiv r.hasFDerivAt.fderiv.symm

lemma continuous (p : Scalene v) (e : ExitImpulse.regular v q)
    (m : Data) (g : ℝ) (y : Point) :
    ContinuousAt (field m v g) (q,y) :=
  (strict p e m g y).hasFDerivAt.continuousAt

end
end Three.ExitSmooth
