import RayLockSlope

/-! The gap ratio has a quadratic test whose differential is the longitudinal projection. -/
namespace Three.RayLock
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve ExitColumn RealPhase.Data OpenBarrier LaunchChart SampleMode SampleWindow OpenImpulse OpenBox OpenPortal RayTest RayCenter RayRegion RaySeed
variable {m : Data} {v q b w Y : Point} {g d s t δ x y a u c : ℝ} {e n ℓ : V ℝ} {r : Snapshot} {H : Track} {h : Params → Track} {E : ℝ}

def value (x y : ℝ) (z : Point) := (y^2*speed z .x - x^2*speed z .y)/(2*x*y)

lemma zero (x y : ℝ) (h : y * first v=x*second v) : value x y v=0 := by
  have z:=congrArg (fun r=>r^2) h
  simp only [RayRegion.first,RayRegion.second,RealPhase.dist,mul_pow,Real.sq_sqrt (RealPhase.sq_nonneg _)] at z
  simp only [value,ImpulseSieve.speed,norm2,sub_eq_zero.mpr z,zero_div]

lemma smooth (x y : ℝ) (w : Point) : AnalyticAt ℝ (value x y) w := by
  have a : AnalyticAt ℝ (fun y : Point => y) w := analyticAt_id
  have p (j : Fin 3) : AnalyticAt ℝ (fun y => edgeAt y .x j) w := by
    simp only [at_x]; exact PathForce.coord a _
  have q (j : Fin 3) : AnalyticAt ℝ (fun y => edgeAt y .y j) w := by
    simp only [at_y]; exact PathForce.coord a _
  have z : AnalyticAt ℝ (fun y=>speed y .x) w :=
    (((p 0).mul (p 0)).add ((p 1).mul (p 1))).add ((p 2).mul (p 2))
  have l : AnalyticAt ℝ (fun y=>speed y .y) w :=
    (((q 0).mul (q 0)).add ((q 1).mul (q 1))).add ((q 2).mul (q 2))
  unfold value
  simp only [div_eq_mul_inv]
  exact ((analyticAt_const.mul z).sub (analyticAt_const.mul l)).mul analyticAt_const

lemma shift (r : Ordered v e x y) (w : Point) (t : ℝ) :
    value x y (v+t • w) = value x y v + t * RayFrame.difference e x y w + t^2 * value x y w := by
  have a:=r.left
  have b:=r.right
  simp only [value,ImpulseSieve.speed,norm2,RayFrame.apply_difference,PathForce.edge_add,
    PathForce.edge_smul,add_dot,dot_add,mul_dot,dot_mul,r.first,r.second,
    dot_comm (edgeAt w .x) e,dot_comm (edgeAt w .y) e]
  field_simp
  ring

end
end Three.RayLock
