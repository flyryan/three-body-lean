module

public import ThreeBody.EscapePairBounds

/-! # Rescaling the two force estimates with the growing outer height -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

namespace Pair

lemma State.outer_gravity (S : State L b p) (hr : 10000 ≤ b/L) :
    ‖gravity p‖ ≤ 12/(b/L)^2 := by
  have hp : 0 < b/L := by linarith only [hr]
  have hh : Lift.high p := ⟨hr.trans S.tall,S.len⟩
  exact (forces_far hh).2.trans (div_le_div_of_nonneg_left (by norm_num)
    (pow_pos hp 2) (pow_le_pow_left₀ hp.le S.tall 2))

namespace Together
variable (P : Together L b p q)
include P

lemma factor {n : ℕ} (hn : n ≤ 4) : 20000/(b/L)^n ≤ K L/b^n := by
  rw [div_pow,div_div_eq_mul_div]
  exact div_le_div_of_nonneg_right (power_scale P.one hn) (pow_nonneg P.bp.le _)

lemma tide_le : ‖tide p‖ ≤ K L/b^3 :=
  (tide_bound (x := base p) (y := outer p) P.high P.left.base_le P.left.tall).trans
    (P.factor (by decide))

lemma gravity_le : ‖gravity p‖ ≤ K L/b^2 := by
  exact (P.left.outer_gravity P.high).trans
    ((div_le_div_of_nonneg_right (by norm_num : (12:ℝ) ≤ 20000) (sq_nonneg _)).trans
      (P.factor (by decide)))

lemma tide_change : ‖tide p - tide q‖ ≤ 160*K L*loss p q b := by
  have hh := tide_diff (x := base p) (x' := base q) (y := outer p) (y' := outer q)
    P.high P.left.base_le P.right.base_le P.left.tall P.right.tall
  have hk := P.kp
  have hb := P.bp
  have h₁ := mul_le_mul (P.factor (by decide : 3 ≤ (4:ℕ))) P.base_le
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (P.factor (by decide : 4 ≤ (4:ℕ))) (Y_nn p q)
  have h₃ : 0 ≤ K L/b^4 * Y p q := mul_nonneg (by positivity) (Y_nn p q)
  refine (hh.trans (add_le_add h₁ h₂)).trans ?_
  unfold loss
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

lemma gravity_change : ‖gravity p - gravity q‖ ≤ 160*K L*motion p q b := by
  have hh := gravity_diff (x := base p) (x' := base q) (y := outer p) (y' := outer q)
    P.high P.left.base_le P.right.base_le P.left.tall P.right.tall
  have hk := P.kp
  have hb := P.bp
  have h₁ := mul_le_mul (P.factor (by decide : 3 ≤ (4:ℕ)))
    (add_le_add_left P.base_le (Y p q)) (add_nonneg (norm_nonneg _) (Y_nn _ _))
      (by positivity)
  have hf : K L/b^3 ≤ K L/b^2 := by
    rw [show b^3 = b^2*b by ring]
    exact div_le_div_of_nonneg_left hk.le (by positivity)
      (le_mul_of_one_le_right (by positivity) P.bone)
  have hu := mul_le_mul_of_nonneg_right hf (D_nn p q)
  have h₃ : 0 ≤ K L/b^3 * Y p q := mul_nonneg (by positivity) (Y_nn p q)
  refine (hh.trans h₁).trans ?_
  unfold motion
  simp only [div_eq_mul_inv] at hu h₃ ⊢
  linarith only [hu,h₃]

lemma loss_product : K L/b^3*D p q ≤ K L*loss p q b := by
  have hb := P.bp
  have hk := P.kp
  have h₃ : 0 ≤ K L/b^4 * Y p q := mul_nonneg (by positivity) (Y_nn p q)
  unfold loss
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

lemma motion_product : K L/b^2*D p q ≤ K L*motion p q b := by
  have hb := P.bp
  have hk := P.kp
  have h₃ : 0 ≤ K L/b^3 * Y p q := mul_nonneg (by positivity) (Y_nn p q)
  unfold motion
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [h₃]

end Together
end Pair

end ThreeBody.Release.Escape.Lift
