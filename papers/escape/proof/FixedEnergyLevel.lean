import FixedEnergyBudget

/-! The starting energy is fixed and the angular vector changes by a known factor. -/
namespace Three.FixedEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField KeplerScale Filter Topology
variable {m : Data} {p : State} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


theorem hit (e : ImpulseBridge.Eligible m p) (g : feasible m p h d) :
    m.energy (start m p h d).1 (start m p h d).2 = h := by
  rw [as_scale g,KeplerScale.energy m (Real.sqrt_pos.mpr g.1),
    ←launched m p ScaleRay.Path.speed]
  change ((Real.sqrt d)⁻¹)^2 * m.energy
    (LaunchChart.launch m 1 (ScaleFamily.factor m p (h*d)) p).1
    (LaunchChart.launch m 1 (ScaleFamily.factor m p (h*d)) p).2 = h
  rw [ScaleFamily.speed_budget,(ScaleFamily.reaches e g.2).2,
    inv_pow,Real.sq_sqrt g.1.le,mul_comm h,inv_mul_cancel_left₀ g.1.ne']

theorem spin (m : Data) (p : State) (h d : ℝ) :
    m.angular (start m p h d).1 (start m p h d).2 =
      (d*speed m p h d) • m.angular (m.body p.1) (m.body p.2) := by
  simp only [start,LaunchChart.launch,TailFlight.bodies,TailPair.stretch,body_scale,ang]

theorem launchable (e : ImpulseBridge.Eligible m p) (g : feasible m p h d) :
    ∃ I Q V, (0:ℝ) ∈ I ∧ (Q 0,V 0) = start m p h d ∧ m.CartesianMotion I Q V := by
  obtain ⟨I,Q,V,i,b,l,z⟩ := m.local_existence (ordinary e g)
  exact ⟨I,Q,V,i,Prod.ext b l,z⟩

end
end Three.FixedEnergy
