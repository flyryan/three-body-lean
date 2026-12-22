import FieldEnergyExplicit

/-! A nearby exact launch at the original positive energy with explicit position and speed bounds. -/
namespace Three.FieldEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h x : ℝ} {n : ℕ} {c : Fin n → ℝ}


def origin (m : Data) (p : State) := ScaleFamily.budget m p 1

theorem at_unit (m : Data) (p : State) :
    origin m p = m.energy (m.body p.1) (m.body p.2) := by
  simp [origin,ScaleFamily.budget,ScaleFamily.kinetic,ScaleFamily.potential,Data.energy]

theorem bounds (e : ImpulseBridge.Eligible m p) (j : 0 < origin m p)
    (a : 1 < d) :
    1/d < FixedEnergy.speed m p (origin m p) d ∧
    FixedEnergy.speed m p (origin m p) d < 1 := by
  obtain ⟨k,u⟩ := ScaleFamily.positive e
  have D : 0 < d := one_pos.trans a
  have g : FixedEnergy.feasible m p (origin m p) d :=
    ⟨D,lt_trans (neg_neg_of_pos u) (mul_pos j D)⟩
  have b := FixedEnergy.speed_pos e g
  have J := (ScaleFamily.reaches e g.2).2
  have r : d * FixedEnergy.speed m p (origin m p) d ^ 2 * ScaleFamily.kinetic m p =
      origin m p*d + ScaleFamily.potential m p := by
    rw [FixedEnergy.speed,mul_pow,inv_pow,Real.sq_sqrt D.le,←mul_assoc,
      mul_inv_cancel₀ D.ne',one_mul]
    exact sub_eq_iff_eq_add.mp J
  have v : origin m p = ScaleFamily.kinetic m p - ScaleFamily.potential m p := by
    simp [origin,ScaleFamily.budget]
  have i : 1 < d * FixedEnergy.speed m p (origin m p) d ^ 2 := by
    apply lt_of_mul_lt_mul_right _ k.le
    rw [r,one_mul]
    nlinarith [mul_pos j (sub_pos.mpr a)]
  have t : FixedEnergy.speed m p (origin m p) d < 1 := by
    by_contra! z
    have t := mul_le_mul_of_nonneg_left (show 1 ≤ FixedEnergy.speed m p (origin m p) d ^ 2 by
      nlinarith) D.le
    have w := mul_le_mul_of_nonneg_right t k.le
    rw [r] at w
    nlinarith [mul_pos u (sub_pos.mpr a)]
  refine ⟨(div_lt_iff₀ D).mpr ?_,t⟩
  apply lt_of_lt_of_le i
  rw [mul_comm _ d]
  exact mul_le_mul_of_nonneg_left (by nlinarith) D.le

end
end Three.FieldEnergy
