module

public import ThreeBody.SpaceExplicit

/-! # A real Lipschitz bound on the full unit ball of the compactified field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma real_diagonal_lip {d : ℕ} {A : Sphere [×d]→L[ℝ] Sphere} {K : ℝ}
    (hA : ‖A‖ ≤ K) {x y : Sphere} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖A (fun _ => x) - A (fun _ => y)‖ ≤ (d*K)*‖x-y‖ := by
  have he := A.toMultilinearMap.map_sub_map_piecewise
    (fun _ => x) (fun _ => y) Finset.univ
  simp only [Finset.piecewise_univ,Finset.mem_univ,true_implies,
    ContinuousMultilinearMap.coe_coe] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin d, K * (‖x-y‖ * (1:ℝ)^(d-1)) := by
      apply Finset.sum_le_sum
      intro i _
      refine (A.le_opNorm _).trans ?_
      rw [← replace_one_prod i]
      apply mul_le_mul hA _ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        ((norm_nonneg _).trans hA)
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      by_cases hij : i = j
      · subst j
        simp
      simp only [ite_eq_right hij]
      split
      · exact hx
      · exact hy
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_pow]; ring

theorem sphereField_lip {M : Masses} {e : ℝ} {x y : Sphere}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖sphereField M e x - sphereField M e y‖ ≤ (486 * fieldWeight M e) * ‖x-y‖ := by
  obtain ⟨A,B,hA,hB,he⟩ := sphere_budgets M e
  rw [he,he,add_sub_add_comm]
  exact ((norm_add_le _ _).trans (add_le_add
    (real_diagonal_lip hA hx hy) (real_diagonal_lip hB hx hy))).trans_eq (by norm_num; ring)

end ThreeBody.Space
