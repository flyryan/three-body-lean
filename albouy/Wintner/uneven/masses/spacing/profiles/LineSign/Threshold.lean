module

public import LineSign.Regions

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

theorem trunk_barrier : Window.gate 740 14 Gates.trunk (barrier)=true := by decide +kernel

end Pencil

end LineSign
