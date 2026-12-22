import OffsetRankWeight

/-! Pointwise test on the product with an integer approximate inverse. -/
namespace Three.OffsetRank
noncomputable section
open Finset
variable {X : Fin 8 → Fin 8 → ℝ} {P B L H : Fin 8 → Fin 8 → ℤ} {i k : Fin 8}

def entry (X : RealTable) (B : Table) (i k : Fin 8) : ℝ :=
  ∑ j, ((unit:ℝ)*X i j)*(B j k:ℝ)

lemma distance (b : bounds L H P) (h : boxes L H X) (B : Table) (i k : Fin 8) :
    |entry X B i k - (target i k:ℝ)| ≤ (residual P B i k:ℝ) := by
  have e : |entry X B i k - ∑ j, (P i j:ℝ)*(B j k:ℝ)| ≤ ∑ j, |(B j k:ℝ)| := by
    unfold entry
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (close b h i j)
  unfold residual
  push_cast
  exact le_trans (abs_sub_le _ (∑ j, (P i j:ℝ)*(B j k:ℝ)) _)
    ((add_le_add_left e _).trans_eq (add_comm _ _))

lemma small (b : bounds L H P) (h : boxes L H X) (t : test P B) (i k : Fin 8) :
    |entry X B i k - (target i k:ℝ)| ≤ (unit:ℝ)*(unit:ℝ)/16 := by
  have d : (16:ℝ)*(residual P B i k:ℝ) ≤ (unit:ℝ)*(unit:ℝ) := by
    exact_mod_cast (t i k)
  exact (distance b h B i k).trans (by linarith)

end
end Three.OffsetRank
