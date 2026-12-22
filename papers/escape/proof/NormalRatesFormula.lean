import NormalDriveFinal

/-! Differentiate both the radial and nonradial scalar factors. -/
namespace Three.NormalRates
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} {l' k' : ℝ}

lemma formula (v x y : Point) (i : Edge) :
    rateB v x i y= -(OpenImpulse.factor v x i ^ 2)*
      ((2*size v x i+center v x i)*rateR v x i y + size v x i*center v y i) := by
  simp only [rateB,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  rfl

lemma paired (p : Shape v x l k) (u : Shape v y l' k') (h : balance v=0) :
    edgeAt x .y ⋆₃ edgeAt y .y = edgeAt x .x ⋆₃ edgeAt y .x := by
  simp only [p.first,p.second,u.first,u.second,add_dot,dot_add,mul_dot,dot_mul,
    fixed h,dot_comm (edgeAt v .z) (edgeAt v .x),
    dot_comm (edgeAt v .z) (edgeAt v .y),OpenEqual.dot_equal h]

lemma agree (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    response m v g .y x=response m v g .x x := by
  have u:=NormalDrive.shape e w h p a g
  have d : ImpulseSieve.speed v .y=ImpulseSieve.speed v .x := (sub_eq_zero.mp h).symm
  simp only [response,formula,p.same_factor h,p.same_center h,p.same_size h,
    u.same_center h,rateR_apply,d,paired p u h]

lemma radial_factor (p : Shape v x l k) (w : Window v) (a : Ahead v x) :
    OpenImpulse.factor v x .z=1/(2*center v x .z^2) := by
  rw [OpenImpulse.factor,p.last_size w a]
  rw [show center v x .z*(center v x .z+center v x .z)=2*center v x .z^2 by ring,one_div]

theorem radial (p : Shape v x l k) (w : Window v) (a : Ahead v x)
    (m : Data) (g : ℝ) :
    response m v g .z x= -center v (OpenImpulse.U m v g x) .z/center v x .z^3 := by
  have j : rateR v x .z (OpenImpulse.U m v g x)=center v (OpenImpulse.U m v g x) .z := by
    have n:=(a .z).ne'
    rw [rateR_apply,p.last_size w a,show edgeAt x .z = center v x .z • edgeAt v .z
      by rw [p.last_center w,p.last],mul_dot,mul_div_assoc,mul_div_cancel_left₀ _ n]
    rfl
  rw [response,formula,j,p.last_size w a,radial_factor p w a]
  have n:=(a .z).ne'
  field_simp
  ring
end
end Three.NormalRates
