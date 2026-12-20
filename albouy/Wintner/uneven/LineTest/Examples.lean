module

public import LineTest.Verdict
public import StepTest.Examples

@[expose] public section
namespace LineTest
open Set Filter Topology Horizon Tilt Four Compass Survey LineGuard
open scoped Matrix
variable {x : Input} {f : Label→Label} {u : Row Label ℝ} {G l : ℝ}
  {a b c d : ℚ} {I : Set ℝ} {q v : ℝ→Row Label ℝ}

open Input Verdict

set_option maxHeartbeats 10000000 in
theorem specimen : answer (build 195 52 21 780 4 9 36 1 16 9)=no := by
  rw [answer, StepTest.remaining]
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem changed : StepTest.answer (build 2264 32 451 2624 4 9 36 1 16 9)=centralGap ∧
    answer (build 2264 32 451 2624 4 9 36 1 16 9)=no := by
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem unresolved : answer (build 92 16 13 272 4 9 36 1 16 9)=centralGap := by
  decide +kernel

end LineTest
