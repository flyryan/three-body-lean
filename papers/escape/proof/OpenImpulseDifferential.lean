import OpenImpulseRow

/-! Differentiate the two coefficients without dividing by a transverse displacement. -/
namespace Three.OpenImpulse
noncomputable section
open RealPhase ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle SampleTerm SampleTuple
variable {v q w Y : Point} {m : Data} {i : Edge} {s t d g : ℝ} {X : ℝ → Point}


def rateR (v q : Point) (i : Edge) : Observe :=
  (size v q i)⁻¹ • (center v q i • moment v i + radial v q i)

lemma rateR_apply (v q : Point) (i : Edge) (Y : Point) :
    rateR v q i Y = (edgeAt q i ⋆₃ edgeAt Y i) / speed v i / size v q i := by
  simp only [rateR,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul,radial_apply,
    impact_apply,sub_dot,mul_dot]
  change _ * (_ * center v Y i + _) = _
  simp only [center,cov]
  ring

lemma size_rate (p : Apart v) (e : Ahead v (X t)) (u : HasDerivAt X Y t) (i : Edge) :
    HasDerivAt (fun r => size v (X r) i) (rateR v (X t) i Y) t := by
  have a := dist_deriv (hasDerivAt_pi.mp u) e.apart i
  rw [rateR_apply,speed_sq]
  unfold size
  convert! a.div_const (RealPhase.dist v i) using 1
  have d := p i
  have j := e.apart i
  field_simp

def rateB (v q : Point) (i : Edge) : Observe :=
  (-(factor v q i ^ 2)) • ((2 * size v q i + center v q i) • rateR v q i +
    size v q i • moment v i)

lemma factor_rate (p : Apart v) (e : Ahead v (X t)) (u : HasDerivAt X Y t) (i : Edge) :
    HasDerivAt (fun r => factor v (X r) i) (rateB v (X t) i Y) t := by
  have a := size_rate p e u i
  have b := (a.mul (a.add (center_rate u v i))).inv (e.ne p i)
  convert! b using 1
  simp only [Pi.mul_apply,Pi.add_apply,rateB,factor,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  change _ * (_ * _ + _ * center v Y i) = _
  rw [inv_pow]
  ring

end
end Three.OpenImpulse
