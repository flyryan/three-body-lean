import NormalModesSecond

/-! The normal offsets enter the scalar reading only through the difference of their squares. -/
namespace Three.NormalModes
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def amount (m : Data) (v b : Point) :=
  -m.m₁*(ImpulseSieve.area b v .x^2-ImpulseSieve.area b v .y^2)

def balanceTerm (m : Data) (v x : Point) (g : ℝ) :=
  (2*m.m₁+m.m₂)*mid v*minus m v x g-m.m₂*side v*plus m v x g

theorem reduce (e : m.m₁=m.m₃) (h : balance v=0) (p : Shape v x l k)
    (d : response m v g .y x=response m v g .x x) (b : Point) :
    result m v x b g=amount m v b*balanceTerm m v x g := by
  have u:=plus_eq e h p d b
  have y:=minus_eq e h p d b
  unfold result NormalAxis.scalar amount balanceTerm
  linear_combination (m.m₁*m.m₂*side v*(ImpulseSieve.area b v .x-ImpulseSieve.area b v .y))*u -
    (m.m₁*(2*m.m₁+m.m₂)*mid v*(ImpulseSieve.area b v .x+ImpulseSieve.area b v .y))*y
end
end Three.NormalModes
