import FieldEnergyData

/-! The product of total energy and starting size tests the necessary speed multiplier. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


theorem root (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental K (h*d)) :
    Transcendental K (ScaleFamily.factor m (q,v) (h*d)) := by
  intro y
  apply t
  have j := (ScaleFamily.reaches e g.2).2
  rw [←j]
  exact ((y.pow 2).mul (algebraic (kinetic b u))).sub (algebraic (potential b u))

theorem clocks (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental K (h*d)) (a : ∀ i, c i ∈ K)
    (j : ∀ i, 0 < c i) (o : StrictMono c) :
    KeplerScale.Law m (FixedEnergy.start m (q,v) h d) c := by
  rw [FixedEnergy.as_scale g]
  apply KeplerScale.transfer (Real.sqrt_pos.mpr g.1)
  apply KeplerScale.rule
  intro f
  exact ScaleRay.Path.observes
    (ScaleScalar.exact_at b u e a j o (ScaleFamily.reaches e g.2).1 (root b u e g t) f)

theorem covers (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental K (h*d)) :
    FixedEnergy.Complete m (q,v) h d := by
  exact FixedEnergy.complete e g (clocks b u e g t (fun _ => one_mem K)
    (fun _ => one_pos) (fun i j k => by omega))

end
end Three.FieldEnergy
