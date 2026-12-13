module

public import ThreeBody.SpaceTightLogs

/-! # The exact number of terms required by the original geometric bound -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Steps
variable {M : Masses} {e s t u : ℝ} {z : ℝ → Phase} {v w : ℝ → Sphere}
  {A B : Sphere} {N j m p : ℕ} {angles : ℕ → ℝ} {Y : ℕ → Sphere}

lemma decisive_bound :
    let r : ℝ := -Real.log (1-1/1743392201)
    let b : ℝ := 79*Real.log 2+21*Real.log 3+Real.log (1+1/3486784401)
    0 < r ∧ 135687317687*r < b ∧ b < 135687317688*r := by
  obtain ⟨h₂,h₂',h₃,h₃'⟩ := binary_ternary_logs
  have ha := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |(1:ℝ)/1743392201| < 1) 2)
  have hb := abs_le.mp (Real.abs_log_sub_add_sum_range_le
    (by norm_num : |-((1:ℝ)/3486784401)| < 1) 1)
  rw [sub_neg_eq_add] at hb
  norm_num [Finset.sum_range_succ] at ha hb
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- The comparison concerns this geometric majorant alone. It leaves the
true truncation error and the costs of other algorithms open. -/
theorem exact_geometric_threshold (N : ℕ) :
    seriesRemainder |targetArg 20| N < (1/2:ℝ)^80 ↔ 135687317688 ≤ N := by
  rw [clock_log_twenty]
  obtain ⟨hr,h₁,h₂⟩ := decisive_bound
  constructor
  · intro h
    by_contra! he
    have hn : (N:ℝ) ≤ 135687317687 := by exact_mod_cast (by omega : N ≤ 135687317687)
    exact (h₁.trans h).not_ge (mul_le_mul_of_nonneg_right hn hr.le)
  · intro h
    have hn : (135687317688:ℝ) ≤ N := by exact_mod_cast h
    exact h₂.trans_le (mul_le_mul_of_nonneg_right hn hr.le)

theorem tight_multiple (H : Run M e z) (p m : ℕ) :
    ‖diskPath M e z (targetArg m) -
      chain M e (tightTerms p m) (fun _ => 1/2) (pack (z 0) 0) m‖ < (1/2:ℝ)^p := by
  rw [diskPath,target_time]
  exact tight_exact H (by intro i _; norm_num) p le_rfl

theorem tight_comparison (H : Run M e z) :
    (∀ N, seriesRemainder |targetArg 20| N < (1/2:ℝ)^80 ↔ 135687317688 ≤ N) ∧
    20 * tightTerms 80 20 = 1820 ∧
    ‖diskPath M e z (targetArg 20) -
      chain M e (tightTerms 80 20) (fun _ => 1/2) (pack (z 0) 0) 20‖ < (1/2:ℝ)^80 :=
  ⟨exact_geometric_threshold, rfl, tight_multiple H 80 20⟩

end Steps

end ThreeBody.Space
