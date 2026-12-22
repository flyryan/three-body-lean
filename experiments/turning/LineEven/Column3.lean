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

private lemma cell3_0 : sample 3 0 = expected 3 0 := by decide +kernel
private lemma cell3_1 : sample 3 1 = expected 3 1 := by decide +kernel
private lemma cell3_2 : sample 3 2 = expected 3 2 := by decide +kernel
private lemma cell3_3 : sample 3 3 = expected 3 3 := by decide +kernel
private lemma cell3_4 : sample 3 4 = expected 3 4 := by decide +kernel
private lemma cell3_5 : sample 3 5 = expected 3 5 := by decide +kernel

lemma grid_3 (j : Fin 6) : sample 3 j = expected 3 j := by
  fin_cases j
  · exact cell3_0
  · exact cell3_1
  · exact cell3_2
  · exact cell3_3
  · exact cell3_4
  · exact cell3_5

end

end LineEven
