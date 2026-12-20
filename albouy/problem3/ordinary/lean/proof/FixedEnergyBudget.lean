import KeplerScaleFinal

/-! Choose a speed to hit a prescribed energy at a prescribed length. -/
namespace Three.FixedEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField KeplerScale Filter Topology
variable {m : Data} {p : State} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


def feasible (m : Data) (p : State) (h d : ℝ) :=
  0 < d ∧ -ScaleFamily.potential m p < h*d

def speed (m : Data) (p : State) (h d : ℝ) :=
  (Real.sqrt d)⁻¹ * ScaleFamily.factor m p (h*d)

def start (m : Data) (p : State) (h d : ℝ) :=
  LaunchChart.launch m d (speed m p h d) p

theorem as_scale (g : feasible m p h d) :
    start m p h d = change (Real.sqrt d)
    (ScaleRay.Path.speed.launch (m.restore p) (ScaleFamily.factor m p (h*d))) := by
  rw [←launched m p ScaleRay.Path.speed]
  change start m p h d = change (Real.sqrt d)
    (LaunchChart.launch m 1 (ScaleFamily.factor m p (h*d)) p)
  simp only [start,speed,change,LaunchChart.launch,TailFlight.bodies,TailPair.stretch,
    one_smul,body_scale,Real.sq_sqrt g.1.le,twice]

theorem speed_pos (e : ImpulseBridge.Eligible m p) (g : feasible m p h d) :
    0 < speed m p h d :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr g.1)) (ScaleFamily.reaches e g.2).1

theorem ordinary (e : ImpulseBridge.Eligible m p) (g : feasible m p h d) :
    m.Valid (start m p h d) := by
  rw [as_scale g]
  exact KeplerScale.valid (Real.sqrt_pos.mpr g.1)
    (ScaleRay.Path.speed.valid (placement m (FreeRank.clear e)) (ScaleFamily.reaches e g.2).1)

end
end Three.FixedEnergy
