import NormalDiffFinal

/-! The equal masses diagonalize the two edge responses. -/
namespace Three.NormalModes
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def common (m : Data) (v x : Point) (g : ℝ) :=
  m.m₂*ExitColumn.wt v g .x*OpenImpulse.factor v x .x+2*m.m₁*ExitColumn.wt v g .z*OpenImpulse.factor v x .z

def opposed (m : Data) (v x : Point) (g : ℝ) :=
  (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*OpenImpulse.factor v x .x

lemma row_add (e : m.m₁=m.m₃) (h : balance v=0) (g : ℝ) (a : Edge → ℝ) :
    row m v g .x a + row m v g .y a =
      m.m₂*ExitColumn.wt v g .x*(a .x + a .y)+2*m.m₁*ExitColumn.wt v g .z*a .z := by
  simp only [NormalPull.row,tri,ExitPlane.coupling,Data.leftMass,Data.rightMass,ExitColumn.wt,OpenEqual.weights h,←e]
  ring

lemma row_sub (e : m.m₁=m.m₃) (h : balance v=0) (g : ℝ) (a : Edge → ℝ) :
    row m v g .x a - row m v g .y a =
      (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*(a .x - a .y) := by
  simp only [NormalPull.row,tri,ExitPlane.coupling,Data.leftMass,Data.rightMass,ExitColumn.wt,OpenEqual.weights h,←e]
  ring

lemma row_last (m : Data) (v : Point) (g : ℝ) (a : Edge → ℝ) :
    row m v g .z a = row m v g .x a + row m v g .y a := by
  simp only [NormalPull.row,tri,ExitPlane.coupling]
  ring

lemma add (e : m.m₁=m.m₃) (h : balance v=0) (p : Shape v x l k) (g : ℝ) (b : Point) :
    variation m v x b g .x + variation m v x b g .y =
      common m v x g*(ImpulseSieve.area b v .x+ImpulseSieve.area b v .y) := by
  rw [variation,variation,row_add e h,p.same_factor h,NormalPull.sum,common]
  ring

lemma sub (e : m.m₁=m.m₃) (h : balance v=0) (p : Shape v x l k) (g : ℝ) (b : Point) :
    variation m v x b g .x - variation m v x b g .y =
      opposed m v x g*(ImpulseSieve.area b v .x-ImpulseSieve.area b v .y) := by
  rw [variation,variation,row_sub e h,p.same_factor h,opposed]
  ring
end
end Three.NormalModes
