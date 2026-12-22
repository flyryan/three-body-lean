import LockHessian

namespace Three.Locked
noncomputable section
open Filter Topology RealPhase ExitWave ExitPlane ExitLine ImpulseGeometry ImpulseSieve
  ExitColumn ExitKernel ExitAngle OpenImpulse
variable {v b q q' Y : Point} {m : Data} {g δ s t : ℝ} {x y z : V ℝ}

/-! Compute the variation of the scalar energy and record linearity
of the next directional derivative. -/

lemma move_rate (q b : Point) : HasDerivAt (fun t : ℝ=>q+t • b) b 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add q

namespace Axes

variable (R : Axes v)

set_option maxHeartbeats 750000 in
include R in
lemma energy_rate (eq : m.m₁=m.m₃) (e : Ahead v q) (Y : Point) (g : ℝ) :
    HasDerivAt (fun t:ℝ=>energy m v g (q+t • Y)) (flux m v g q Y) 0 := by
  have u:=move_rate q Y
  have t : Ahead v (q+(0:ℝ) • Y):=by simpa using e
  have j (i : Edge) : HasDerivAt (fun t : ℝ =>piece v (q+t • Y) i)
      (OpenImpulse.diff v q i Y) 0 := by
    simpa only [zero_smul,add_zero] using OpenImpulse.edge_rate (X:=fun t : ℝ=>q + t • Y) (t:=0) R.window.apart t u i
  have a:=j .x
  have b:=j .y
  have c:=j .z
  have d:=(((((dot_rate a a).add (dot_rate b b)).const_mul
    (-m.m₁*m.m₂*(m.m₁+m.m₂)/2*(ExitColumn.wt v g .x)^2)).add
      ((dot_rate a b).const_mul (m.m₁^2*m.m₂*(ExitColumn.wt v g .x)^2))).sub
      ((dot_rate (a.add b) c).const_mul (m.m₁^2*m.m₂*ExitColumn.wt v g .x*ExitColumn.wt v g .z))).sub
      ((dot_rate c c).const_mul (m.m₁^3*(ExitColumn.wt v g .z)^2))
  convert! d using 1
  simp only [flux,OpenImpulse.U,tri,zero_smul,add_zero,Pi.add_apply,PathForce.edge_add,
    ExitColumn.edge,coupling,Data.leftMass,Data.rightMass,←eq,R.weight,add_dot,dot_add,
    dot_mul,dot_comm (piece v q .x) _,dot_comm (piece v q .y) _,
    dot_comm (piece v q .z) _]
  ring

lemma direction (eq : m.m₁=m.m₃) (e : Ahead v q) (g : ℝ) :
    HasDerivAt (fun t:ℝ=>energy m v g (q+t • R.test m)) (response m v g q) 0 := by
  rw [R.transpose eq e]
  exact R.energy_rate eq e _ _

end Axes

lemma smooth_response (p : Apart v) (e : Ahead v q) (m : Data) (g : ℝ) :
    DifferentiableAt ℝ (response m v g) q := by
  have u:=OpenRegular.smooth p e m g
  have a:=(u.fderiv.hasStrictFDerivAt.clm_apply u.hasStrictFDerivAt).neg.hasFDerivAt
  have r : DifferentiableAt ℝ (fun z:Point=>OpenRegular.field m v g (z,U m v g z)) q := by
    apply DifferentiableAt.congr_of_eventuallyEq a.differentiableAt
    filter_upwards [OpenRegular.stable e] with z j
    exact congrArg Neg.neg (OpenRegular.derivative p j m g (U m v g z)).symm
  exact ((OpenReading.linear v).toContinuousLinearMap.differentiableAt.comp q r)

def responseD (m : Data) (v : Point) (g : ℝ) (q : Point) := fderiv ℝ (response m v g) q

lemma measure (p : Apart v) (e : Ahead v q) (m : Data) (g : ℝ) (b : Point) :
    HasDerivAt (fun t:ℝ=>response m v g (q+t • b)) (responseD m v g q b) 0 := by
  have a := move_rate q b
  simpa only [Function.comp_def,zero_smul,add_zero,responseD] using
    ((smooth_response (q:=q+(0:ℝ) • b) p (by simpa using e) m g).hasFDerivAt.comp_hasDerivAt 0 a)

end
end Three.Locked
