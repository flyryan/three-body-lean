module

public import LineMarks.Response

@[expose] public section
namespace LineMarks
noncomputable section
open LineDigits Pack

set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

theorem data8_3 : same 8 3 (
    (lit 9116319744 +
    (-lit 23253221376)*n +
    (-lit 3666345984)*k +
    lit 792723456*k*k) +
    ((-lit 130799370240))*w) := by decide +kernel

theorem data8_4 : same 8 4 (
    ((-lit 30387732480) +
    lit 20676870144*k)) := by decide +kernel

end

end LineMarks
