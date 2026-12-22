import NormalModesFinal

/-! Resolve each impulse into its own velocity and the velocity of the third side. -/
namespace Three.NormalDrive
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def first (v x : Point) (l : ℝ) :=
  (size v x .x)⁻¹+(l-center v x .x)*OpenImpulse.factor v x .x

lemma x_piece (p : Shape v x l k) :
    piece v x .x=first v x l • edgeAt v .x+(k*OpenImpulse.factor v x .x) • edgeAt v .z := by
  rw [piece,impact_apply,p.first,first]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma y_piece (p : Shape v x l k) (h : balance v=0) :
    piece v x .y=first v x l • edgeAt v .y+(k*OpenImpulse.factor v x .x) • edgeAt v .z := by
  rw [piece,impact_apply,p.second,first,p.same_size h,p.same_center h,p.same_factor h]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma z_piece (p : Shape v x l k) (w : Window v) (a : Ahead v x) :
    piece v x .z=(center v x .z)⁻¹ • edgeAt v .z := by
  rw [piece,p.last_size w a,p.axial w,smul_zero,add_zero]

def along (m : Data) (v x : Point) (l g : ℝ) :=
  (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*first v x l

def kept (m : Data) (v x : Point) (l k g : ℝ) :=
  ExitColumn.wt v g .x*(m.m₂*k*OpenImpulse.factor v x .x-m.m₁*first v x l)

def extra (m : Data) (v x : Point) (l k g : ℝ) :=
  kept m v x l k g + m.m₁*ExitColumn.wt v g .z/center v x .z
end
end Three.NormalDrive
