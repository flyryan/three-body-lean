module

public import ThreeBody.EscapePairRates

/-! # Cancellation of the unperturbed oscillator in the derivative of its energy -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

namespace Pair

def perturb (p q : Phase) :=
  (innerEnergy p-innerEnergy q) • root q + (residual p-residual q)

def slope (p q : Phase) :=
  2*⟪rate p-rate q,perturb p q⟫ - change p*‖root p-root q‖^2

lemma split_bend (p q : Phase) :
    bend p - bend q = innerEnergy p • (root p-root q) + perturb p q := by
  rw [bend_eq,bend_eq,perturb]
  module

lemma osc_deriv (P : Run z T) (Q : Run w T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun r => osc (z r) (w r)) (slope (z t) (w t)) t := by
  have hh := ((P.dw ht).sub (Q.dw ht)).norm_sq.sub
    ((P.dh ht).mul ((P.du ht).sub (Q.du ht)).norm_sq)
  convert! hh using 1
  simp only [Function.comp_apply,Pi.sub_apply]
  rw [slope,split_bend,inner_add_right,real_inner_smul_right,
    real_inner_comm (root (z t)-root (w t)) (rate (z t)-rate (w t))]
  ring

namespace Together
variable (P : Together L b p q)
include P

lemma perturb_bound : ‖perturb p q‖ ≤ 10*H p q + 162400*K L*loss p q b := by
  rw [perturb]
  refine (norm_add_le _ _).trans (add_le_add ?_ P.residual_change)
  rw [norm_smul,Real.norm_eq_abs,mul_comm 10]
  exact mul_le_mul_of_nonneg_left P.right.small (H_nn _ _)

lemma work_bound :
    ⟪rate p-rate q,perturb p q⟫ ≤ D p q * (10*H p q + 162400*K L*loss p q b) :=
  (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul P.rate_le P.perturb_bound (norm_nonneg _) (D_nn _ _)))

lemma error_bound :
    |change p * ‖root p - root q‖^2| ≤ 1280*K L*loss p q b*D p q := by
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖root p - root q‖)]
  have hk := P.kp
  have hb := P.bp
  have hh := mul_le_mul P.energy_rate (pow_le_pow_left₀ (norm_nonneg _) P.root_le 2)
    (sq_nonneg _) (by positivity)
  have hw := mul_le_mul_of_nonneg_right P.loss_product (D_nn p q)
  linarith only [hh,hw]

lemma slope_bound : slope p q ≤ D p q*(20*H p q + 326080*K L*loss p q b) := by
  unfold slope
  linarith only [P.work_bound,(abs_le.mp P.error_bound).1]

lemma slope_target (ha : budget L ≤ A) :
    slope p q ≤ A*D p q*(H p q + D p q/b^3 + Y p q/b^4) := by
  have hh : 20 ≤ A :=
    (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 20) (K_big P.one)).trans
      (P.contained ha (by norm_num))
  have hl : 326080*K L ≤ A := P.contained ha (by norm_num)
  have hu := add_le_add (mul_le_mul_of_nonneg_right hh (H_nn p q))
    (mul_le_mul_of_nonneg_right hl P.loss_nn)
  refine P.slope_bound.trans ((mul_le_mul_of_nonneg_left hu (D_nn p q)).trans_eq ?_)
  unfold loss
  ring

end Together
end Pair

end ThreeBody.Release.Escape.Lift
