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

private lemma cell0_0 : sample 0 0 = expected 0 0 := by decide +kernel
private lemma cell0_1 : sample 0 1 = expected 0 1 := by decide +kernel
private lemma cell0_2 : sample 0 2 = expected 0 2 := by decide +kernel
private lemma cell0_3 : sample 0 3 = expected 0 3 := by decide +kernel
private lemma cell0_4 : sample 0 4 = expected 0 4 := by decide +kernel
private lemma cell0_5 : sample 0 5 = expected 0 5 := by decide +kernel

lemma grid_0 (j : Fin 6) : sample 0 j = expected 0 j := by
  fin_cases j
  · exact cell0_0
  · exact cell0_1
  · exact cell0_2
  · exact cell0_3
  · exact cell0_4
  · exact cell0_5

end

end LineEven
