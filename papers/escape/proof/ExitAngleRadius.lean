import ExitAngleRead

/-! Derivative of a length in speed units. -/
namespace Three.ExitAngle
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


def size (v q : Point) (i : Edge) := RealPhase.dist q i / RealPhase.dist v i

lemma size_ne (p : Scalene v) (h : Apart q) (i : Edge) : size v q i ≠0 :=
  div_ne_zero (h i) (p.apart i)

lemma size_sq (v q : Point) (i : Edge) :
    size v q i ^ 2 = center v q i ^ 2 + liftSq v q i := by
  simp only [size,div_pow,RealPhase.dist,Real.sq_sqrt (RealPhase.sq_nonneg _),liftSq,
    speed,norm2]
  ring

lemma speed_sq (v : Point) (i : Edge) :
    speed v i = RealPhase.dist v i ^ 2 := by
  simp only [speed,norm2,RealPhase.dist,Real.sq_sqrt (RealPhase.sq_nonneg _)]

lemma shift_cov (p : Scalene v) (q Y : Point) (i : Edge) :
    center v q i * center v Y i + radial v q i Y =
      (edgeAt q i ⋆₃ edgeAt Y i)/speed v i := by
  rw [radial_apply,impact_apply,sub_dot,mul_dot,center,center,cov,cov]
  have n:=(p.positive i).ne'
  field_simp
  ring

lemma size_rate (p : Scalene v) (u : HasDerivAt X Y t) (e : Apart (X t)) (i : Edge) :
    HasDerivAt (fun r=>size v (X r) i)
      ((center v (X t) i*center v Y i+radial v (X t) i Y)/size v (X t) i) t := by
  have a:=dist_deriv (hasDerivAt_pi.mp u) e i
  rw [shift_cov p,speed_sq]
  unfold size
  convert! a.div_const (RealPhase.dist v i) using 1
  have d:=p.apart i
  have j:=e i
  field_simp

lemma clear (a : 0<liftSq v q i) : RealPhase.dist q i≠0 := by
  intro e
  have r:=size_sq v q i
  rw [size,e,zero_div,zero_pow (show (2:ℕ)≠0 by decide)] at r
  exact (add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) a).ne r

end
end Three.ExitAngle
