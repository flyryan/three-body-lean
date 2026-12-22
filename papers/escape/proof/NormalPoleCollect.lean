import NormalRatesFinal

/-! Collect the two high-order poles before forming the final scalar. -/
namespace Three.NormalPole
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive 
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

lemma edges (a b G J Z T R : ℝ) (d : R≠0) (e : R+T≠0) (f : Z≠0) :
    let S := (R*(R+T))⁻¹
    2*a*J*(-(b*G*(R⁻¹-(T-Z)*S)+2*a*J/Z)/Z^3)+
      (b*G*S+2*a*J*(1/(2*Z^2)))^2 =
    (b*G*S)^2-2*a*b*G*J*(R+T)⁻¹/Z^3-3*a^2*J^2/Z^4 := by
  dsimp only
  field_simp
  ring

def keptPlus (m : Data) (v x : Point) (l k g : ℝ) :=
  m.m₂*ExitColumn.wt v g .x*NormalRates.regular m v x l k g+
    (m.m₂*ExitColumn.wt v g .x*OpenImpulse.factor v x .x)^2

def keptMinus (m : Data) (v x : Point) (l k g : ℝ) :=
  (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*NormalRates.regular m v x l k g+
    opposed m v x g^2

def denom (v x : Point) :=
  size v x .x*(size v x .x+center v x .x)^2*center v x .z

theorem plus_read (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    plus m v x g=keptPlus m v x l k g+
      m.m₂*ExitColumn.wt v g .x*NormalRates.simple m v g/denom v x -
      2*m.m₁*m.m₂*ExitColumn.wt v g .x*ExitColumn.wt v g .z*(size v x .x+center v x .x)⁻¹/center v x .z^3-
      3*m.m₁^2*(ExitColumn.wt v g .z)^2/center v x .z^4 := by
  rw [plus,NormalRates.radial p w a,NormalDrive.radial e w h p a,
    NormalModes.common,NormalRates.radial_factor p w a,NormalRates.first e w h p a]
  have u:=edges m.m₁ m.m₂ (ExitColumn.wt v g .x) (ExitColumn.wt v g .z)
    (center v x .z) (center v x .x) (size v x .x) (a.pos w.apart .x).ne'
      (add_pos (a.pos w.apart .x) (a .x)).ne' (a .z).ne'
  unfold keptPlus denom OpenImpulse.factor
  dsimp only at u
  linear_combination u

theorem minus_read (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    minus m v x g=keptMinus m v x l k g+
      (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*NormalRates.simple m v g/denom v x := by
  rw [minus,NormalRates.first e w h p a,keptMinus,denom]
  ring
end
end Three.NormalPole
