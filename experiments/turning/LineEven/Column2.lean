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

private lemma cell2_0 : sample 2 0 = expected 2 0 := by decide +kernel
private lemma cell2_1 : sample 2 1 = expected 2 1 := by decide +kernel
private lemma cell2_2 : sample 2 2 = expected 2 2 := by decide +kernel
private lemma cell2_3 : sample 2 3 = expected 2 3 := by decide +kernel
private lemma cell2_4 : sample 2 4 = expected 2 4 := by decide +kernel
private lemma cell2_5 : sample 2 5 = expected 2 5 := by decide +kernel

lemma grid_2 (j : Fin 6) : sample 2 j = expected 2 j := by
  fin_cases j
  · exact cell2_0
  · exact cell2_1
  · exact cell2_2
  · exact cell2_3
  · exact cell2_4
  · exact cell2_5

end

end LineEven
