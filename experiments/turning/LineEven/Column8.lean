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

private lemma cell8_0 : sample 8 0 = expected 8 0 := by decide +kernel
private lemma cell8_1 : sample 8 1 = expected 8 1 := by decide +kernel
private lemma cell8_2 : sample 8 2 = expected 8 2 := by decide +kernel
private lemma cell8_3 : sample 8 3 = expected 8 3 := by decide +kernel
private lemma cell8_4 : sample 8 4 = expected 8 4 := by decide +kernel
private lemma cell8_5 : sample 8 5 = expected 8 5 := by decide +kernel

lemma grid_8 (j : Fin 6) : sample 8 j = expected 8 j := by
  fin_cases j
  · exact cell8_0
  · exact cell8_1
  · exact cell8_2
  · exact cell8_3
  · exact cell8_4
  · exact cell8_5

end

end LineEven
