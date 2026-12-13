module

public import ThreeBody.EscapePairProducts

/-! # Differences of energy, torque, outer acceleration and outer velocity -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

namespace Pair

namespace Together
variable (P : Together L b p q)
include P

lemma energy_rate : |change p| ≤ 20*(K L/b^3) := by
  rw [change,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hh := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul P.left.flow_le P.tide_le (norm_nonneg _) (by norm_num))
  linarith only [hh]

lemma energy_gap : |change p - change q| ≤ 3236*K L*loss p q b := by
  rw [change,change,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₀ := inner_product (flowBase p) (flowBase q) (tide p) (tide q)
  have h₁ := mul_le_mul P.flow_le P.tide_le (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have h₂ := mul_le_mul P.right.flow_le P.tide_change (norm_nonneg _) (by norm_num)
  linarith only [h₀,h₁,h₂,P.loss_product]

lemma torque_rate : |torque p| ≤ 10000*(K L/b^3) := by
  have hh := (area_norm _ _).trans
    (mul_le_mul P.left.small P.residual_bound (norm_nonneg _) (by norm_num))
  unfold torque
  linarith only [hh]

lemma torque_gap : |torque p - torque q| ≤ 1632000*K L*loss p q b := by
  have h₀ := area_product (root p) (root q) (residual p) (residual q)
  have h₁ := mul_le_mul P.root_le P.residual_bound (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have h₂ := mul_le_mul P.right.small P.residual_change (norm_nonneg _) (by norm_num)
  unfold torque
  linarith only [h₀,h₁,h₂,P.loss_product]

lemma speed_gap :
    ‖length p • gravity p - length q • gravity q‖ ≤ 16160*K L*motion p q b := by
  have hh := scaled_product (length p) (length q) (gravity p) (gravity q)
  rw [abs_of_nonneg (length_nn q)] at hh
  have h₁ := mul_le_mul P.length_le P.gravity_le (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have h₂ := mul_le_mul P.right.len P.gravity_change (norm_nonneg _) (by norm_num)
  linarith only [hh,h₁,h₂,P.motion_product]

lemma outer_gap :
    ‖length p • speed p - length q • speed q‖ ≤ 160*L*(D p q + V p q) := by
  have hh := scaled_product (length p) (length q) (speed p) (speed q)
  rw [abs_of_nonneg (length_nn q)] at hh
  have h₁ := mul_le_mul P.length_le P.left.speed_le (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have h₂ := mul_le_mul_of_nonneg_right P.right.len (V_nn p q)
  have h₃ := mul_le_mul_of_nonneg_right P.one (V_nn p q)
  unfold V at *
  linarith only [hh,h₁,h₂,h₃,norm_nonneg (speed p-speed q)]

lemma contained (ha : budget L ≤ A) {c : ℝ} (hc : c ≤ 10000000) : c*K L ≤ A := by
  exact (mul_le_mul_of_nonneg_right hc P.kp.le).trans ha

lemma energy_target (ha : budget L ≤ A) :
    |change p - change q| ≤ A*loss p q b :=
  P.energy_gap.trans (mul_le_mul_of_nonneg_right
    (P.contained ha (by norm_num)) P.loss_nn)

lemma torque_target (ha : budget L ≤ A) :
    |torque p - torque q| ≤ A*loss p q b :=
  P.torque_gap.trans (mul_le_mul_of_nonneg_right
    (P.contained ha (by norm_num)) P.loss_nn)

lemma speed_target (ha : budget L ≤ A) :
    ‖length p • gravity p - length q • gravity q‖ ≤ A*motion p q b :=
  P.speed_gap.trans (mul_le_mul_of_nonneg_right
    (P.contained ha (by norm_num)) P.motion_nn)

lemma outer_target (ha : budget L ≤ A) :
    ‖length p • speed p - length q • speed q‖ ≤ A*(D p q + V p q) := by
  refine P.outer_gap.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg (D_nn _ _) (V_nn _ _)))
  exact (mul_le_mul_of_nonneg_left P.lk (by norm_num : (0:ℝ) ≤ 160)).trans
    (P.contained ha (by norm_num))

end Together
end Pair

end ThreeBody.Release.Escape.Lift
