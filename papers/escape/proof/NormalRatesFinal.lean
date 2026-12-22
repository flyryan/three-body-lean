import NormalRatesCancellation

/-! Isolate the simple radial pole in the derivative of the common factor. -/
namespace Three.NormalRates
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} {l' k' : ℝ}

def regular (m : Data) (v x : Point) (l k g : ℝ) :=
  let R:=size v x .x
  let T:=center v x .x
  let Z:=center v x .z
  let L:=NormalDrive.along m v x l g
  let K:=kept m v x l k g
  (-(OpenImpulse.factor v x .x^2))*((2*R+T)*((L*T+
      2*mid v*(Z*K+m.m₁*ExitColumn.wt v g .z)/ImpulseSieve.speed v .x)/R) +
      R*(L+2*mid v*K/ImpulseSieve.speed v .x))

def simple (m : Data) (v : Point) (g : ℝ) :=
  -2*m.m₁*ExitColumn.wt v g .z*mid v/ImpulseSieve.speed v .x

theorem first (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    response m v g .x x=regular m v x l k g +
      simple m v g/(size v x .x*(size v x .x+center v x .x)^2*center v x .z) := by
  rw [response,formula,cancellation e w h p a,center_rate (NormalDrive.shape e w h p a g) w,extra]
  have d:=speed_ne w.apart .x
  have n:=(a .z).ne'
  have s:=(a.pos w.apart .x).ne'
  have t:=(add_pos (a.pos w.apart .x) (a .x)).ne'
  simp only [regular,simple,OpenImpulse.factor]
  field_simp
  ring
end
end Three.NormalRates
