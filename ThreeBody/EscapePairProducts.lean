module

public import ThreeBody.EscapePairForces

/-! # Elementary variation rules for products of regularized variables -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape.Lift

open scoped RealInnerProductSpace

variable {L R A T δ t b : ℝ} {p q : Phase} {z w : ℝ → Phase}

namespace Pair

lemma complex_product (a a' b b' : ℂ) :
    ‖a*b-a'*b'‖ ≤ ‖a-a'‖*‖b‖ + ‖a'‖*‖b-b'‖ := by
  rw [show a*b-a'*b' = (a-a')*b + a'*(b-b') by ring]
  simpa only [norm_mul] using norm_add_le ((a-a')*b) (a'*(b-b'))

lemma scaled_product (a a' : ℝ) (b b' : ℂ) :
    ‖a • b-a' • b'‖ ≤ |a-a'| * ‖b‖ + |a'| * ‖b-b'‖ := by
  rw [show a • b-a' • b' = (a-a') • b + a' • (b-b') by module]
  simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le ((a-a') • b) (a' • (b-b'))

lemma inner_product (a a' b b' : ℂ) :
    |⟪a,b⟫-⟪a',b'⟫| ≤ ‖a-a'‖*‖b‖ + ‖a'‖*‖b-b'‖ := by
  rw [show ⟪a,b⟫-⟪a',b'⟫ = ⟪a-a',b⟫+⟪a',b-b'⟫ by rw [inner_sub_left,inner_sub_right]; ring]
  exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))

lemma area_norm (a b : ℂ) : |area a b| ≤ ‖a‖*‖b‖ := by
  have hh : area a b = ⟪Complex.I*a,b⟫ := by
    simp only [area,Complex.inner,map_mul,Complex.mul_re,Complex.mul_im,Complex.conj_re,
      Complex.conj_im,Complex.I_re,Complex.I_im]
    ring
  rw [hh]
  simpa only [norm_mul,Complex.norm_I,one_mul] using abs_real_inner_le_norm (Complex.I*a) b

lemma area_product (a a' b b' : ℂ) :
    |area a b-area a' b'| ≤ ‖a-a'‖*‖b‖ + ‖a'‖*‖b-b'‖ := by
  have hh : area a b-area a' b' = area (a-a') b + area a' (b-b') := by
    simp only [area,Complex.sub_re,Complex.sub_im]
    ring
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add (area_norm _ _) (area_norm _ _))

def multiplier (p : Phase) := length p • conj (root p)
def residual (p : Phase) := multiplier p * tide p
def torque (p : Phase) := area (root p) (residual p)

lemma residual_eq (p : Phase) : residual p = length p • (conj (root p) * tide p) := by
  rw [residual,multiplier,smul_mul_assoc]

lemma bend_eq (p : Phase) : bend p = innerEnergy p • root p + residual p := by
  rw [bend,residual_eq]

lemma momentum_rate {z : ℝ → Phase} (P : Run z T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun t => momentum (z t)) (torque (z t)) t := by
  have h := area_deriv (P.du ht) (P.dw ht)
  have hd (x : ℂ) : area x x = 0 := by unfold area; ring
  have he (p : Phase) : area (root p) (bend p) = torque p := by
    rw [bend_eq,torque]
    simp only [area,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  simp only [Function.comp_apply,hd,zero_add,he] at h
  exact h

lemma State.multiplier_bound (h : State L b p) : ‖multiplier p‖ ≤ 1000 := by
  rw [multiplier,norm_smul_of_nonneg (length_nn _),Complex.norm_conj]
  exact (mul_le_mul h.len h.small (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

namespace Together
variable (P : Together L b p q)
include P

lemma factor_gap : ‖multiplier p-multiplier q‖ ≤ 2400*D p q := by
  have hh := scaled_product (length p) (length q) (conj (root p)) (conj (root q))
  rw [Complex.norm_conj,abs_of_nonneg (length_nn _),← map_sub,Complex.norm_conj] at hh
  refine hh.trans ?_
  have h₁ := mul_le_mul P.length_le P.left.small (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have h₂ := mul_le_mul P.right.len P.root_le (norm_nonneg _) (by norm_num)
  linarith only [h₁,h₂]

lemma residual_bound : ‖residual p‖ ≤ 1000*(K L/b^3) := by
  rw [residual,norm_mul]
  exact mul_le_mul P.left.multiplier_bound P.tide_le (norm_nonneg _) (by norm_num)

lemma residual_change : ‖residual p-residual q‖ ≤ 162400*K L*loss p q b := by
  refine (complex_product _ _ _ _).trans ?_
  have h₁ := mul_le_mul P.factor_gap P.tide_le (norm_nonneg _)
    (mul_nonneg (by norm_num) (D_nn _ _))
  have h₂ := mul_le_mul P.right.multiplier_bound P.tide_change (norm_nonneg _) (by norm_num)
  linarith only [h₁,h₂,P.loss_product]

end Together
end Pair

end ThreeBody.Release.Escape.Lift
