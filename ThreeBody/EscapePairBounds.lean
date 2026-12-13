module

public import ThreeBody.EscapePairData

/-! # The stable oscillator controls both the regularized displacement and its rate -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

namespace Pair

def K (L : ℝ) := 20000*L^4
def budget (L : ℝ) := 10000000*K L

lemma power_scale {n : ℕ} (hL : 1 ≤ L) (hn : n ≤ 4) : 20000*L^n ≤ K L :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hn) (by norm_num)

lemma K_big (hL : 1 ≤ L) : 1 ≤ K L := by
  unfold K
  linarith only [one_le_pow₀ hL (n := 4)]

lemma budget_one (hL : 1 ≤ L) : 1 ≤ budget L := by
  unfold budget
  linarith only [K_big hL]

lemma D_nn (p q : Phase) : 0 ≤ D p q := sqrt_nonneg _
lemma Y_nn (p q : Phase) : 0 ≤ Y p q := norm_nonneg _
lemma V_nn (p q : Phase) : 0 ≤ V p q := norm_nonneg _
lemma H_nn (p q : Phase) : 0 ≤ H p q := abs_nonneg _

lemma State.len (h : State L b p) : length p ≤ 100 := by
  have hl := pow_le_pow_left₀ (norm_nonneg _) h.small 2
  unfold length
  linarith only [hl]

lemma State.base_le (h : State L b p) : ‖base p‖ ≤ 100 := (base_norm p).trans_le h.len

lemma State.flow_le (h : State L b p) : ‖flowBase p‖ ≤ 10 := by
  rw [flowBase,norm_mul]
  exact (mul_le_mul h.small h.slow (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)

lemma State.osc_decomp (h : State L b p) (q : Phase) :
    ‖rate p-rate q‖^2 + ‖root p-root q‖^2/50 ≤ osc p q := by
  unfold osc
  linarith only [mul_le_mul_of_nonneg_right h.bound (sq_nonneg ‖root p-root q‖)]

namespace Together
variable (P : Together L b p q)
include P

lemma lp : 0 < L := zero_lt_one.trans_le P.one
lemma bone : 1 ≤ b := by linarith only [P.one,P.above]
lemma bp : 0 < b := zero_lt_one.trans_le P.bone
lemma kp : 0 < K L := zero_lt_one.trans_le (K_big P.one)
lemma high : 10000 ≤ b/L := (le_div_iff₀ P.lp).mpr P.above
lemma lk : L ≤ K L := by
  have h := power_scale P.one (by decide : 1 ≤ (4:ℕ))
  linarith only [P.lp,h]

lemma nonneg : 0 ≤ osc p q := le_trans (by positivity) (P.left.osc_decomp q)
lemma square : D p q ^ 2 = osc p q := sq_sqrt P.nonneg

lemma rate_le : ‖rate p-rate q‖ ≤ D p q := by
  apply le_of_sq_le_sq _ (D_nn _ _)
  rw [P.square]
  linarith only [P.left.osc_decomp q,sq_nonneg ‖root p-root q‖]

lemma root_le : ‖root p-root q‖ ≤ 8*D p q := by
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (D_nn _ _))
  rw [mul_pow,P.square]
  linarith only [P.left.osc_decomp q,sq_nonneg ‖rate p-rate q‖,P.nonneg]

lemma base_le : ‖base p-base q‖ ≤ 160*D p q := by
  rw [base,base,sq_sub_sq,norm_mul]
  have hu : ‖root p + root q‖ ≤ 20 :=
    (norm_add_le _ _).trans (by linarith only [P.left.small,P.right.small])
  exact (mul_le_mul hu P.root_le (norm_nonneg _) (by norm_num)).trans_eq (by ring)

lemma length_le : |length p - length q| ≤ 160*D p q := by
  rw [← base_norm,← base_norm]
  exact (abs_norm_sub_norm_le _ _).trans P.base_le

lemma flow_le : ‖flowBase p-flowBase q‖ ≤ 18*D p q := by
  rw [show flowBase p-flowBase q =
    (root p-root q)*rate p + root q*(rate p-rate q) by unfold flowBase; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hh := mul_le_mul P.root_le P.left.slow (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have hi := mul_le_mul P.right.small P.rate_le (norm_nonneg _) (by norm_num)
  linarith only [hh,hi]

lemma loss_nn : 0 ≤ loss p q b := by
  have := P.bp
  have := D_nn p q
  have := Y_nn p q
  unfold loss
  positivity

lemma motion_nn : 0 ≤ motion p q b := by
  have := P.bp
  have := D_nn p q
  have := Y_nn p q
  unfold motion
  positivity

end Together
end Pair

end ThreeBody.Release.Escape.Lift
