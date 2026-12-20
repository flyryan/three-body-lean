import SpinEnergyRealize

/-! The squared angular momentum belongs to the scalar input field. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


theorem cross_entry {x y : V ℝ} (a : ∀ i, x i ∈ K) (b : ∀ i, y i ∈ K)
    (i : Fin 3) : (x ×₃ y) i ∈ K := by
  fin_cases i
  · exact sub_mem (mul_mem (a 1) (b 2)) (mul_mem (a 2) (b 1))
  · exact sub_mem (mul_mem (a 2) (b 0)) (mul_mem (a 0) (b 2))
  · exact sub_mem (mul_mem (a 0) (b 1)) (mul_mem (a 1) (b 0))

theorem member (b : ScaleScalar.Mass K m) (u : Geometry K q v) :
    J m (q,v) ∈ K := by
  obtain ⟨a,d,y⟩ := FieldEnergy.entries b u.positions
  obtain ⟨i,t,s⟩ := FieldEnergy.entries b u.velocities
  apply FieldEnergy.square
  intro j
  exact add_mem (add_mem (mul_mem b.first (cross_entry a i j))
    (mul_mem b.second (cross_entry d t j))) (mul_mem b.third (cross_entry y s j))

theorem trans (b : ScaleScalar.Mass K m) (u : Geometry K q v)
    (e : ImpulseBridge.Eligible m (q,v)) (g : FixedEnergy.feasible m (q,v) h d)
    (t : Transcendental K (h * momentum m (FixedEnergy.start m (q,v) h d))) :
    Transcendental K (h*d) := by
  rw [identify e g] at t
  intro z
  apply t
  rw [profile,div_eq_mul_inv]
  exact ((z.mul (z.add (FieldEnergy.algebraic (FieldEnergy.potential b u)))).mul
    (FieldEnergy.algebraic (member b u))).mul (FieldEnergy.algebraic (inv_mem (FieldEnergy.kinetic b u)))

end
end Three.SpinEnergy
