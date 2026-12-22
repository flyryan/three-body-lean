import NormalDrivePieces

/-! In the impulse only the coefficient parallel to the outer edge has a radial pole. -/
namespace Three.NormalDrive
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

lemma columns (m : Data) (v x : Point) (g : ℝ) (i : Edge) :
    edgeAt (OpenImpulse.U m v g x) i =
    -(ExitColumn.wt v g .x*coupling m i .x) • piece v x .x+
    -(ExitColumn.wt v g .y*coupling m i .y) • piece v x .y+
    -(ExitColumn.wt v g .z*coupling m i .z) • piece v x .z := by
  simp only [OpenImpulse.U,tri,PathForce.edge_add,ExitColumn.edge]

theorem shape (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    Shape v (OpenImpulse.U m v g x) (along m v x l g) (extra m v x l k g) := by
  constructor <;> rw [columns,x_piece p,y_piece p h,z_piece p w a] <;>
    funext i <;>
    simp only [extra,along,kept,ExitPlane.coupling,Data.leftMass,Data.rightMass,ExitColumn.wt,
      OpenEqual.weights h,←e,at_z,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem radial (e : m.m₁=m.m₃) (w : Window v) (h : balance v=0)
    (p : Shape v x l k) (a : Ahead v x) (g : ℝ) :
    center v (OpenImpulse.U m v g x) .z =
      m.m₂*ExitColumn.wt v g .x*((size v x .x)⁻¹-
        (center v x .x-center v x .z)*OpenImpulse.factor v x .x)+2*m.m₁*ExitColumn.wt v g .z/center v x .z := by
  rw [(shape e w h p a g).last_center w,p.last_center w]
  unfold along extra kept first
  rw [p.last_center w]
  ring
end
end Three.NormalDrive
