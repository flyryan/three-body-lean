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

private lemma cell5_0 : sample 5 0 = expected 5 0 := by decide +kernel
private lemma cell5_1 : sample 5 1 = expected 5 1 := by decide +kernel
private lemma cell5_2 : sample 5 2 = expected 5 2 := by decide +kernel
private lemma cell5_3 : sample 5 3 = expected 5 3 := by decide +kernel
private lemma cell5_4 : sample 5 4 = expected 5 4 := by decide +kernel
private lemma cell5_5 : sample 5 5 = expected 5 5 := by decide +kernel

lemma grid_5 (j : Fin 6) : sample 5 j = expected 5 j := by
  fin_cases j
  · exact cell5_0
  · exact cell5_1
  · exact cell5_2
  · exact cell5_3
  · exact cell5_4
  · exact cell5_5

end

end LineEven
