module

public import StepTest.Verdict

@[expose] public section
namespace StepTest
open Set Filter Topology Horizon Tilt Four Compass Survey EqualStep
open scoped Matrix
variable {m : Label→ℝ} {u : Row Label ℝ} {I : Set ℝ} {G : ℝ}
  {q v : ℝ→Row Label ℝ} {σ : Equiv.Perm Label} {x : Input}


open Input Verdict

theorem solved : answer (build 63 148 107 126 1 4 9 1 4 1)=no := by
  rw [show build 63 148 107 126 1 4 9 1 4 1=Progression.row 63 148 107 126 from rfl,
      ordered _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

set_option maxHeartbeats 10000000 in
/-- The order is C, A, D, B, with an arbitrary boost suppressed. -/
theorem shuffle : answer (build 148 126 63 107 4 1 1 9 1 4)=no ∧
    answer (build 85 63 63 85 4 1 1 9 1 4)=yes := by
  decide +kernel

set_option maxHeartbeats 10000000 in
/-- Central data on a line at 0, 2, 3 and 6. This has no nontrivial
mass-preserving isometry, and is outside the equal-step converse. -/
theorem remaining : answer (build 195 52 21 780 4 9 36 1 16 9)=centralGap := by
  decide +kernel

end StepTest
