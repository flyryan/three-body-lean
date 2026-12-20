import OffsetRankError

/-! A relation on the original rows persists under right multiplication. -/
namespace Three.OffsetRank
noncomputable section
open Finset
variable {X : Fin 8 → Fin 8 → ℝ} {P B L H : Fin 8 → Fin 8 → ℤ} {i k : Fin 8}

lemma product_zero {u : Fin 8 → ℝ} (v : ∑ i, u i • X i = 0) (B : Table)
    (k : Fin 8) : ∑ i, u i * entry X B i k = 0 := by
  have r (j : Fin 8) : ∑ i, u i * X i j = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun v j
  simp only [entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  calc
    _ = (unit:ℝ)*(∑ i, u i * X i j)*(B j k:ℝ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [r, mul_zero, zero_mul]

lemma target_sum (u : Fin 8 → ℝ) (k : Fin 8) :
    ∑ i, u i * (target i k:ℝ) = u k*((unit:ℝ)*(unit:ℝ)) := by
  simp [target]

lemma deviation {u : Fin 8 → ℝ} (v : ∑ i, u i • X i = 0) (B : Table)
    (k : Fin 8) :
    |u k| * ((unit:ℝ)*(unit:ℝ)) ≤ ∑ i, |u i| * |entry X B i k - (target i k:ℝ)| := by
  have a := Finset.abs_sum_le_sum_abs
    (fun i => u i*(entry X B i k - (target i k:ℝ))) Finset.univ
  simp only [abs_mul, mul_sub, Finset.sum_sub_distrib, product_zero v, target_sum,
    zero_sub, abs_neg] at a
  have d : 0 ≤ (unit:ℝ) := by unfold unit; positivity
  simpa only [← mul_sub, abs_mul, abs_of_nonneg d] using a

end
end Three.OffsetRank
