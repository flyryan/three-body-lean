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

private lemma cell4_0 : sample 4 0 = expected 4 0 := by decide +kernel
private lemma cell4_1 : sample 4 1 = expected 4 1 := by decide +kernel
private lemma cell4_2 : sample 4 2 = expected 4 2 := by decide +kernel
private lemma cell4_3 : sample 4 3 = expected 4 3 := by decide +kernel
private lemma cell4_4 : sample 4 4 = expected 4 4 := by decide +kernel
private lemma cell4_5 : sample 4 5 = expected 4 5 := by decide +kernel

lemma grid_4 (j : Fin 6) : sample 4 j = expected 4 j := by
  fin_cases j
  · exact cell4_0
  · exact cell4_1
  · exact cell4_2
  · exact cell4_3
  · exact cell4_4
  · exact cell4_5

end

end LineEven
