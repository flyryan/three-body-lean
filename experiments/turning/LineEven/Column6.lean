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

private lemma cell6_0 : sample 6 0 = expected 6 0 := by decide +kernel
private lemma cell6_1 : sample 6 1 = expected 6 1 := by decide +kernel
private lemma cell6_2 : sample 6 2 = expected 6 2 := by decide +kernel
private lemma cell6_3 : sample 6 3 = expected 6 3 := by decide +kernel
private lemma cell6_4 : sample 6 4 = expected 6 4 := by decide +kernel
private lemma cell6_5 : sample 6 5 = expected 6 5 := by decide +kernel

lemma grid_6 (j : Fin 6) : sample 6 j = expected 6 j := by
  fin_cases j
  · exact cell6_0
  · exact cell6_1
  · exact cell6_2
  · exact cell6_3
  · exact cell6_4
  · exact cell6_5

end

end LineEven
