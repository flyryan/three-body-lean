import NormalPoleCollect

/-! The singular coefficients depend on the incoming data alone. -/
namespace Three.NormalPole
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def one (m : Data) (v b : Point) (g : ℝ) :=
  amount m v b*((2*m.m₁+m.m₂)^2*mid v-m.m₂^2*side v)*
    ExitColumn.wt v g .x*NormalRates.simple m v g

def three (m : Data) (v b : Point) (g : ℝ) :=
  amount m v b*(2*m.m₁*m.m₂^2*side v*ExitColumn.wt v g .x*ExitColumn.wt v g .z)

def four (m : Data) (v b : Point) (g : ℝ) :=
  amount m v b*(3*m.m₁^2*m.m₂*side v*ExitColumn.wt v g .z^2)

def rest (m : Data) (v x b : Point) (l k g : ℝ) :=
  amount m v b*((2*m.m₁+m.m₂)*mid v*keptMinus m v x l k g-
    m.m₂*side v*keptPlus m v x l k g)

theorem reading (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) (b : Point) :
    result m v x b g = rest m v x b l k g+
      one m v b g/denom v x +
      three m v b g*(size v x .x+center v x .x)⁻¹/center v x .z^3+
      four m v b g/center v x .z^4 := by
  rw [NormalModes.reduce e h p (NormalRates.agree e w h p a g),balanceTerm,
    plus_read e w h p a,minus_read e w h p a,rest,one,three,four]
  ring
end
end Three.NormalPole
