import NormalRestRing

/-! All four coordinates suffice even without a forward inequality. -/
namespace Three.NormalRest
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive NormalPole
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

lemma time (v q : Point) : Fits v q (fun s=>s) := by
  have u : Fits v q (fun s=>s+center v q .x):=coordinate v q 0
  simpa only [add_sub_cancel_right] using u.sub (const v q (center v q .x))

lemma shift (w : Window v) (q : Point) (i : Edge) :
    Fits v q (fun s=>center v (ExitLine.line s v q) i) := by
  simp only [OpenDirection.along w.apart]
  exact (time v q).add (const v q _)

lemma size (v q : Point) : Fits v q (fun s=>ExitAngle.size v (ExitLine.line s v q) .x) :=
  coordinate v q 1

lemma reciprocal (v q : Point) : Fits v q (fun s=>(ExitAngle.size v (ExitLine.line s v q) .x)⁻¹) :=
  coordinate v q 2

lemma factor (w : Window v) (q : Point) :
    Fits v q (fun s=>OpenImpulse.factor v (ExitLine.line s v q) .x) := by
  simp only [OpenImpulse.factor,mul_inv_rev,OpenDirection.along w.apart]
  exact (coordinate v q 3).mul (reciprocal v q)

lemma first (w : Window v) (q : Point) (d : ℝ) :
    Fits v q (fun s=>NormalDrive.first v (ExitLine.line s v q) (s+d)) :=
  (reciprocal v q).add ((((time v q).add (const v q d)).sub (shift w q .x)).mul (factor w q))

lemma length (w : Window v) (q : Point) (m : Data) (d g : ℝ) :
    Fits v q (fun s=>NormalDrive.along m v (ExitLine.line s v q) (s+d) g) :=
  (const v q ((2*m.m₁+m.m₂)*ExitColumn.wt v g .x)).mul (first w q d)

lemma kept (w : Window v) (q : Point) (m : Data) (d k g : ℝ) :
    Fits v q (fun s=>NormalDrive.kept m v (ExitLine.line s v q) (s+d) k g) :=
  (const v q (ExitColumn.wt v g .x)).mul (((const v q (m.m₂*k)).mul (factor w q)).sub
    ((const v q m.m₁).mul (first w q d)))
end
end Three.NormalRest
