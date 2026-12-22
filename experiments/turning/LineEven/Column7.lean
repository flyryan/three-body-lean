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

private lemma cell7_0 : sample 7 0 = expected 7 0 := by decide +kernel
private lemma cell7_1 : sample 7 1 = expected 7 1 := by decide +kernel
private lemma cell7_2 : sample 7 2 = expected 7 2 := by decide +kernel
private lemma cell7_3 : sample 7 3 = expected 7 3 := by decide +kernel
private lemma cell7_4 : sample 7 4 = expected 7 4 := by decide +kernel
private lemma cell7_5 : sample 7 5 = expected 7 5 := by decide +kernel

lemma grid_7 (j : Fin 6) : sample 7 j = expected 7 j := by
  fin_cases j
  · exact cell7_0
  · exact cell7_1
  · exact cell7_2
  · exact cell7_3
  · exact cell7_4
  · exact cell7_5

end

end LineEven
