module

public import LineEven.Tables

@[expose] public section
namespace LineEven
noncomputable section
open LineSite (col row)
open LineGrid (eval)
open LineLanes

set_option maxRecDepth 6500
set_option maxHeartbeats 5000000

private lemma cell10_0 : sample 10 0 = expected 10 0 := by decide +kernel
private lemma cell10_1 : sample 10 1 = expected 10 1 := by decide +kernel
private lemma cell10_2 : sample 10 2 = expected 10 2 := by decide +kernel
private lemma cell10_3 : sample 10 3 = expected 10 3 := by decide +kernel
private lemma cell10_4 : sample 10 4 = expected 10 4 := by decide +kernel
private lemma cell10_5 : sample 10 5 = expected 10 5 := by decide +kernel

lemma grid_10 (j : Fin 6) : sample 10 j = expected 10 j := by
  fin_cases j
  · exact cell10_0
  · exact cell10_1
  · exact cell10_2
  · exact cell10_3
  · exact cell10_4
  · exact cell10_5

end

end LineEven
