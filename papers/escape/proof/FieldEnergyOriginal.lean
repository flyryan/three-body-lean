import FieldEnergyNear

/-! Perturb the two test geometries by a common exact factor while preserving their original energies. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


def Near (m : Data) (p : State) (h d ε : ℝ) :=
  let s := FixedEnergy.speed m p h d
  1 < d ∧ d < 1+ε ∧ 1-ε < s ∧ s < 1 ∧
  m.energy (m.body p.1) (m.body p.2) = h ∧ AtSize A m p h d

theorem nearby (b : ScaleScalar.Mass A m) (u : Geometry A q v)
    (e : ImpulseBridge.Eligible m (q,v))
    (j : 0 < origin m (q,v)) {ε : ℝ} (a : ε ∈ A) (y : 0 < ε) :
    Near m (q,v) (origin m (q,v)) (1+ε*ScaleScalar.factor) ε := by
  obtain ⟨w,i,t⟩ := ScaleScalar.near_one a y
  let d := 1+ε*ScaleScalar.factor
  have D : 0 < d := one_pos.trans w
  obtain ⟨l,f⟩ := bounds e j w
  have F : 1-ε < 1/d := by
    rw [lt_div_iff₀ D]
    have r : 1 < d := w
    have p : d < 1+ε := i
    nlinarith [mul_pos (sub_pos.mpr r) y]
  have J : origin m (q,v) ∈ A := by
    simpa only [origin,ScaleFamily.budget,one_pow,one_mul] using
      sub_mem (kinetic b u) (potential b u)
  have g : FixedEnergy.feasible m (q,v) (origin m (q,v)) d :=
    ⟨D,lt_trans (neg_neg_of_pos (ScaleFamily.positive e).2) (mul_pos j D)⟩
  exact ⟨w,i,F.trans l,f,(at_unit _ _).symm,algebraic_energy b u e g J j.ne' t⟩

open ImpulseSpan

theorem one : origin ScaleScalar.first (points 1,speeds) = 13/12 := by
  rw [at_unit]
  change ScaleScalar.first.energy (ScaleScalar.first.body (points 1))
    (ScaleScalar.first.body speeds) = _
  rw [←one_smul ℝ speeds,ScaleScalar.energy₁]; norm_num

theorem two : origin ScaleScalar.second (points 2,speeds) = 93/80 := by
  rw [at_unit]
  change ScaleScalar.second.energy (ScaleScalar.second.body (points 2))
    (ScaleScalar.second.body speeds) = _
  rw [←one_smul ℝ speeds,ScaleScalar.energy₂]; norm_num

end
end Three.FieldEnergy
