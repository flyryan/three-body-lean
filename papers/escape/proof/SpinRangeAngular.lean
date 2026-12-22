import SpinRangeLengths

/-! One transverse component of the template angular momentum grows linearly in the offset. -/
namespace Three.SpinRange
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField SpinEnergy ImpulseSpan Filter Topology
variable {m : Data} {K : Subfield ℝ} {d h w x u : ℝ} {k : ℕ}


def coefficient (m : Data) := 6 * (m.m₁+m.m₂) * m.m₃ / m.mass

theorem coeff_pos (m : Data) : 0 < coefficient m :=
  div_pos (mul_pos (mul_pos (by norm_num) (add_pos m.h₁ m.h₂)) m.h₃) m.mass_pos

theorem component (m : Data) (u : ℝ) :
    L m (points u,speeds) 0 = coefficient m * u := by
  have a := m.mass_pos
  norm_num [SpinEnergy.L,Data.angular,body,qx,qy,vx,vy,cross,coefficient]
  field_simp [a.ne']
  unfold Data.mass
  ring

theorem quadratic (m : Data) (k : ℕ) :
    (coefficient m * offset k)^2 ≤ J m (template k) := by
  rw [←component]
  let r := L m (points (offset k),speeds)
  change (r 0)^2 ≤ r 0*r 0 + r 1*r 1 + r 2*r 2
  nlinarith [_root_.sq_nonneg (r 1),_root_.sq_nonneg (r 2)]

theorem nonzero (m : Data) (k : ℕ) : 0 < J m (template k) :=
  lt_of_lt_of_le (pow_pos (mul_pos (coeff_pos m) (zero_lt_one.trans_le (large k))) 2)
    (quadratic m k)

end
end Three.SpinRange
