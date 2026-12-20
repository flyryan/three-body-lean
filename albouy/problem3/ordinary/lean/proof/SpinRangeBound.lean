import SpinRangeAngular

/-! The fixed first edge supplies a positive lower bound for the attraction at every template. -/
namespace Three.SpinRange
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField SpinEnergy ImpulseSpan Filter Topology
variable {m : Data} {K : Subfield ℝ} {d h w x u : ℝ} {k : ℕ}


def binding (m : Data) := m.G*m.m₁*m.m₂/6

theorem binding_pos (m : Data) : 0 < binding m :=
  div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₂) (by norm_num)

theorem lower_U (m : Data) (k : ℕ) : binding m ≤ ScaleFamily.potential m (template k) := by
  change binding m ≤ m.potential (m.body (points (offset k)))
  rw [Data.potential,←Triple.dist_x,←Triple.dist_y,←Triple.dist_z,m.body_pair,ScaleScalar.side]
  have r (f : Edge) : 0 ≤ RealPhase.dist (points (offset k)) f := Real.sqrt_nonneg _
  exact le_trans (le_add_of_nonneg_right
    (div_nonneg (mul_pos (mul_pos m.hG m.h₂) m.h₃).le (r .y))) (le_add_of_nonneg_right
    (div_nonneg (mul_pos (mul_pos m.hG m.h₁) m.h₃).le (r .z)))

def growth (m : Data) := binding m ^ 2 * coefficient m ^ 2

theorem growth_pos (m : Data) : 0 < growth m :=
  mul_pos (pow_pos (binding_pos m) _) (pow_pos (coeff_pos m) _)

theorem estimate (m : Data) (k : ℕ) :
    growth m * (k:ℝ) ≤ ScaleFamily.potential m (template k) ^ 2 * J m (template k) := by
  have l : (k:ℝ) ≤ offset k := le_trans (by simp [base]) (grows k)
  have r : (k:ℝ) ≤ offset k ^ 2 := by nlinarith [large k]
  have e := mul_le_mul_of_nonneg_left r (growth_pos m).le
  refine le_trans e ?_
  rw [growth,mul_assoc,←mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (binding_pos m).le (lower_U m k) 2)
    (quadratic m k) (_root_.sq_nonneg _) (_root_.sq_nonneg _)

end
end Three.SpinRange
