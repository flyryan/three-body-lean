module

public import LineMarks.Response

@[expose] public section
namespace LineMarks
noncomputable section
open LineDigits Pack

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem data9_0 : same 9 0 (
    ((-lit 4125060168155136) +
    lit 17748266431021056*n +
    lit 1280995353427968*k +
    (-lit 3785551207464960)*k*k) +
    ((-lit 10592180565442560))*w) := by decide +kernel

theorem data9_2 : same 9 2 (
    ((-lit 4209903774203904) +
    (-lit 24543174806470656)*n +
    lit 5215955454001152*k +
    lit 4560236807454720*k*k) +
    ((-lit 12328435187712000))*w) := by decide +kernel

theorem data9_4 : same 9 4 (
    (lit 720981983232 +
    lit 1322375970816*n +
    lit 657450860544*k +
    (-lit 764864888832)*k*k) +
    (lit 27437291274240)*w) := by decide +kernel

theorem data9_5 : same 9 5 (
    ((-lit 416009945088) +
    lit 1086653988864*k)) := by decide +kernel

end

end LineMarks
