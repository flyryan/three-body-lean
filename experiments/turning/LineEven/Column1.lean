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

private lemma cell1_0 : sample 1 0 = expected 1 0 := by decide +kernel
private lemma cell1_1 : sample 1 1 = expected 1 1 := by decide +kernel
private lemma cell1_2 : sample 1 2 = expected 1 2 := by decide +kernel
private lemma cell1_3 : sample 1 3 = expected 1 3 := by decide +kernel
private lemma cell1_4 : sample 1 4 = expected 1 4 := by decide +kernel
private lemma cell1_5 : sample 1 5 = expected 1 5 := by decide +kernel

lemma grid_1 (j : Fin 6) : sample 1 j = expected 1 j := by
  fin_cases j
  · exact cell1_0
  · exact cell1_1
  · exact cell1_2
  · exact cell1_3
  · exact cell1_4
  · exact cell1_5

end

end LineEven
