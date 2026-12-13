module

public import ThreeBody.JacobiRates

/-! # Newtonian accelerations in the base and apex coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q : Bodies E}

def crossForce (M : Masses) (Q : Bodies E) :=
  -M.G*M.total/(M.m₂+M.m₃) *
    (M.m₂*(‖Q.2.1-Q.1‖^3)⁻¹+M.m₃*(‖Q.2.2-Q.1‖^3)⁻¹)

theorem apex_accel (M : Masses) (Q : Bodies E) :
    y M (M.accel Q) = crossForce M Q • y M Q + (mass M * force M Q) • x Q := by
  have h := add_pos M.h₂ M.h₃
  have hh := M.h₁
  unfold crossForce force mass Masses.total y x rightGap Masses.accel pull
  match_scalars <;> field_simp <;> ring

lemma force_signs (M : Masses) (hq : triangle Q) :
    along M Q < 0 ∧ crossForce M Q < 0 := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hi : 0 < (‖x Q‖^3)⁻¹ := inv_pos.mpr (pow_pos hb 3)
  have hj : 0 < (‖Q.2.1-Q.1‖^3)⁻¹ := inv_pos.mpr (pow_pos ha 3)
  have hk : 0 < (‖Q.2.2-Q.1‖^3)⁻¹ := inv_pos.mpr (pow_pos hc 3)
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have ht := M.total_pos
  unfold along crossForce
  constructor
  · rw [neg_mul]
    exact neg_lt_zero.mpr (by positivity)
  rw [neg_mul,neg_div,neg_mul]
  exact neg_lt_zero.mpr (by positivity)

/-- When side 2-3 is shortest and side 1-3 longest, the two diagonal
accelerations are strictly ordered under a one-sided mass condition. -/
theorem force_gap (hm : M.m₁ ≤ M.m₃) (hq : triangle Q)
    (ha : d23 Q < d12 Q) (hc : d12 Q ≤ d13 Q) : along M Q < crossForce M Q := by
  obtain ⟨ha',hb',hc'⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have l : ‖Q.2.2-Q.2.1‖ < ‖Q.2.1-Q.1‖ :=
    lt_of_pow_lt_pow_left₀ 2 ha'.le ha
  have w : ‖Q.2.1-Q.1‖ ≤ ‖Q.2.2-Q.1‖ :=
    le_of_sq_le_sq hc hc'.le
  have h₁ : 0 < (‖Q.2.2-Q.2.1‖^3)⁻¹-(‖Q.2.1-Q.1‖^3)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (pow_pos ha' 3) (pow_pos hb' 3)).mpr
      (pow_lt_pow_left₀ l hb'.le (by decide)))
  have h₂ : 0 ≤ (‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.1‖^3)⁻¹ :=
    sub_nonneg.mpr ((inv_le_inv₀ (pow_pos hc' 3) (pow_pos ha' 3)).mpr
      (pow_le_pow_left₀ ha'.le w 3))
  have hh : 0 < M.total*M.m₃-M.m₁*M.m₂ := by
    unfold Masses.total
    linarith only [mul_le_mul_of_nonneg_right hm M.h₂.le,mul_pos M.h₁ M.h₃,sq_pos_of_pos M.h₃]
  have hp := add_pos M.h₂ M.h₃
  have h : 0 < M.G/(M.m₂+M.m₃) *
      ((M.m₂+M.m₃)^2*((‖Q.2.2-Q.2.1‖^3)⁻¹-(‖Q.2.1-Q.1‖^3)⁻¹) +
       (M.total*M.m₃-M.m₁*M.m₂)*((‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.1‖^3)⁻¹)) :=
    mul_pos (div_pos M.grav hp)
      (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hp) h₁) (mul_nonneg hh.le h₂))
  apply sub_pos.mp
  convert! h using 1
  unfold along crossForce Masses.total x rightGap
  field_simp
  ring

end ThreeBody.Release
