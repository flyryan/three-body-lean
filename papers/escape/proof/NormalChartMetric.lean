import NormalChartEdges

/-! The equal centers belong to the same strictly positive height. -/
namespace Three.NormalChart
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} 

lemma Shape.equal_sq (p : Shape v x l k) (h : balance v=0) :
    speed x .y=speed x .x := by
  simp only [ImpulseSieve.speed,norm2,p.first,p.second,add_dot,dot_add,mul_dot,dot_mul,
    NormalAxis.fixed h,dot_comm (edgeAt v .z) (edgeAt v .x),
    dot_comm (edgeAt v .z) (edgeAt v .y),OpenEqual.dot_equal h]

lemma Shape.same_height (p : Shape v x l k) (h : balance v=0) :
    liftSq v x .y=liftSq v x .x := by
  have d : speed v .y=speed v .x := (sub_eq_zero.mp h).symm
  rw [liftSq,liftSq,p.same_center h,p.equal_sq h,d]

lemma Shape.same_size (p : Shape v x l k) (h : balance v=0) :
    size v x .y=size v x .x := by
  have d : speed v .y=speed v .x := (sub_eq_zero.mp h).symm
  change Real.sqrt (speed x .y)/Real.sqrt (speed v .y)=
    Real.sqrt (speed x .x)/Real.sqrt (speed v .x)
  rw [p.equal_sq h,d]

lemma Shape.same_factor (p : Shape v x l k) (h : balance v=0) :
    factor v x .y=factor v x .x := by
  rw [OpenImpulse.factor,OpenImpulse.factor,p.same_center h,p.same_size h]

lemma Shape.axial (p : Shape v x l k) (w : Window v) : impact v .z x=0 :=
  OpenEqual.flat_of_parallel w.apart p.last

lemma Shape.last_size (p : Shape v x l k) (w : Window v) (a : Ahead v x) :
    size v x .z=center v x .z :=
  OpenHeights.equal w.apart a (p.axial w)
end
end Three.NormalChart
