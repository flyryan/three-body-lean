module

public import ThreeBody.SpaceComplexNorm

/-! # Change one multilinear slot at a time for an explicit Lipschitz constant -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {d : ℕ} {K : ℝ} {A : Sphere [×d]→L[ℝ] Sphere}

lemma replace_one_prod (i : Fin d) (b c : ℝ) :
    (∏ j : Fin d, if i = j then c else b) = c * b^(d-1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ite_eq_left rfl]
  congr 1
  have he : (∏ j ∈ Finset.univ.erase i, if i = j then c else b) =
      ∏ _j ∈ Finset.univ.erase i, b := by
    apply Finset.prod_congr rfl
    intro j hj
    exact ite_eq_right (Ne.symm (Finset.mem_erase.mp hj).1)
  rw [he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

lemma complexForm_lip (hA : ‖A‖ ≤ K) {z w : ComplexState} {b : ℝ}
    (hz : splitSize z ≤ b) (hw : splitSize w ≤ b) :
    ‖complexForm A (fun _ => z) - complexForm A (fun _ => w)‖ ≤
      (4 * d * K * b^(d-1)) * ‖z-w‖ := by
  have he := (complexForm A).toMultilinearMap.map_sub_map_piecewise
    (fun _ => z) (fun _ => w) Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies,
    ContinuousMultilinearMap.coe_coe] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, K * (4*‖z-w‖ * b^(d-1)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← replace_one_prod i]
      apply complexForm_le hA
      intro j
      by_cases hij : i = j
      · subst j
        simp [splitSize_le]
      simp only [ite_eq_right hij]
      split
      · exact hz
      · exact hw
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end ThreeBody.Space
