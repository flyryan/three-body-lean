import NormalModesMatrix

/-! Evaluate the differentiated interaction in the sum and difference coordinates. -/
namespace Three.NormalModes
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def plus (m : Data) (v x : Point) (g : ℝ) :=
  m.m₂*ExitColumn.wt v g .x*response m v g .x x+2*m.m₁*ExitColumn.wt v g .z*response m v g .z x+
    common m v x g ^ 2

def minus (m : Data) (v x : Point) (g : ℝ) :=
  (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*response m v g .x x+opposed m v x g ^ 2

lemma variation_z (e : m.m₁=m.m₃) (h : balance v=0) (p : Shape v x l k) (g : ℝ) (b : Point) :
    variation m v x b g .z=common m v x g*(ImpulseSieve.area b v .x+ImpulseSieve.area b v .y) := by
  rw [←add e h p g b,variation,variation,variation,row_last]

lemma plus_eq (e : m.m₁=m.m₃) (h : balance v=0) (p : Shape v x l k)
    (d : response m v g .y x=response m v g .x x) (b : Point) :
    output m v x b g .x + output m v x b g .y =
      plus m v x g*(ImpulseSieve.area b v .x+ImpulseSieve.area b v .y) := by
  rw [output,output,row_add e h]
  simp only [coefficient,p.same_factor h,d,variation_z e h p,NormalPull.sum,plus]
  have j:=add e h p g b
  unfold common at j ⊢
  linear_combination m.m₂*ExitColumn.wt v g .x*OpenImpulse.factor v x .x*j

lemma minus_eq (e : m.m₁=m.m₃) (h : balance v=0) (p : Shape v x l k)
    (d : response m v g .y x=response m v g .x x) (b : Point) :
    output m v x b g .x - output m v x b g .y =
      minus m v x g*(ImpulseSieve.area b v .x-ImpulseSieve.area b v .y) := by
  rw [output,output,row_sub e h]
  simp only [coefficient,p.same_factor h,d,minus]
  have j:=sub e h p g b
  unfold opposed at j ⊢
  linear_combination (2*m.m₁+m.m₂)*ExitColumn.wt v g .x*OpenImpulse.factor v x .x*j
end
end Three.NormalModes
