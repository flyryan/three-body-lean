import NormalAxisFinal

/-! The two edge vectors have the same two coefficients in the velocity basis. -/
namespace Three.NormalChart
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} 

structure Shape (v x : Point) (l k : ℝ) : Prop where
  first : edgeAt x .x = l • edgeAt v .x+k • edgeAt v .z
  second : edgeAt x .y = l • edgeAt v .y+k • edgeAt v .z

lemma initial (e : m.m₁=m.m₃) (h : balance v=0) (δ : ℝ) :
    Shape v (offset m v δ) (OpenEqual.drift m v δ) (m.m₁*OpenEqual.spread v δ) := by
  refine ⟨?_,OpenEqual.right m δ h⟩
  rw [OpenEqual.left m δ h,e]

lemma Shape.shift (p : Shape v x l k) (s : ℝ) :
    Shape v (line s v x) (s+l) k := by
  constructor
  · rw [ExitLine.line,PathForce.edge_add,PathForce.edge_smul,p.first,add_smul,add_assoc]
  rw [ExitLine.line,PathForce.edge_add,PathForce.edge_smul,p.second,add_smul,add_assoc]

lemma Shape.last (p : Shape v x l k) :
    edgeAt x .z=(l+2*k) • edgeAt v .z := by
  rw [at_z,p.first,p.second,at_z]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma Shape.flat (p : Shape v x l k) (i : Edge) : area x v i=0 := by
  cases i
  · rw [ImpulseSieve.area,p.first,dot_add,dot_mul,dot_mul,pole_perp,pole_perp];ring
  · rw [ImpulseSieve.area,p.second,dot_add,dot_mul,dot_mul,pole_perp,pole_perp];ring
  rw [ImpulseSieve.area,p.last,dot_mul,pole_perp,mul_zero]

lemma Shape.same_center (p : Shape v x l k) (h : balance v=0) :
    center v x .y=center v x .x := by
  have d : speed v .y=speed v .x := (sub_eq_zero.mp h).symm
  rw [center,center,ExitPlane.cov,ExitPlane.cov,p.first,p.second,d,dot_add,dot_add,dot_mul,dot_mul,
    dot_mul,dot_mul,NormalAxis.fixed h,←OpenEqual.dot_equal h]

lemma Shape.last_center (p : Shape v x l k) (w : Window v) :
    center v x .z=l+2*k := by
  rw [center,ExitPlane.cov,p.last,dot_mul]
  exact mul_div_cancel_right₀ _ (speed_ne w.apart .z)
end
end Three.NormalChart
