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

private lemma cell9_0 : sample 9 0 = expected 9 0 := by decide +kernel
private lemma cell9_1 : sample 9 1 = expected 9 1 := by decide +kernel
private lemma cell9_2 : sample 9 2 = expected 9 2 := by decide +kernel
private lemma cell9_3 : sample 9 3 = expected 9 3 := by decide +kernel
private lemma cell9_4 : sample 9 4 = expected 9 4 := by decide +kernel
private lemma cell9_5 : sample 9 5 = expected 9 5 := by decide +kernel

lemma grid_9 (j : Fin 6) : sample 9 j = expected 9 j := by
  fin_cases j
  · exact cell9_0
  · exact cell9_1
  · exact cell9_2
  · exact cell9_3
  · exact cell9_4
  · exact cell9_5

end

end LineEven
