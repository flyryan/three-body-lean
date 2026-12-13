module

public import ThreeBody.ShapeEnergy
public import ThreeBody.ShapeEnvelope

/-! # The differential inequality with an adjustable coefficient -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody.Round

def cost (L r : ℝ) := r*(L+2*r*(L+1))

lemma cost_cont (L : ℝ) : Continuous (cost L) := by unfold cost; fun_prop

theorem sharp_barrier {m L W w I D d z A U a r : ℝ}
    (hm : 0 < m) (hi : 0 < I) (hz : 0 ≤ z) (hu : 0 < U)
    (ha : 0 ≤ W) (hb : m*I*A ≤ 2*W) (hc : m*multiplier a*z*U ≤ w)
    (hd : d ≤ L*U) (hs : D^2 ≤ (L+1)*I*U)
    (hr : 0 < r) (hk : cost L r ≤ multiplier a)
    (hn : W - m*r*z*D < 0) :
    0 ≤ w - m*r*(A*D + z*d) := by
  have h₁ : 0 < D := pos_of_mul_pos_right
    (show 0 < m*r*z*D by linarith only [hn,ha]) (by positivity)
  have h₂ : A*D ≤ 2*r*(L+1)*z*U := by
    apply le_of_mul_le_mul_left _ (mul_pos hm hi)
    have h₃ := mul_le_mul_of_nonneg_right hb h₁.le
    have h₄ := mul_lt_mul_of_pos_right (sub_neg.mp hn) h₁
    have h₅ := mul_le_mul_of_nonneg_left hs (show 0 ≤ m*r*z by positivity)
    linarith only [h₃,h₄,h₅]
  have h₃ := mul_le_mul_of_nonneg_left hd hz
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) (mul_pos hm hr).le
  have h₅ := mul_le_mul_of_nonneg_left hk (show 0 ≤ m*z*U by positivity)
  unfold cost at h₅
  linarith only [hc,h₄,h₅]

lemma base_cost {L : ℝ} (hL : 1 ≤ L) : cost L (1/(4*L)) ≤ multiplier 0 := by
  have hl := zero_lt_one.trans_le hL
  rw [multiplier_zero,cost]
  field_simp
  nlinarith only [hL]

lemma base_coeff (m L : ℝ) : coeff m L = m*(1/(4*L)) := by
  rw [coeff,mul_one_div]

end ThreeBody.Round
