module

public import LineSign.Regions

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

theorem broad_flat : Window.gate 327 12 Gates.broad (flat)=true := by decide +kernel

theorem slim_flat : Window.gate 419 12 Gates.slim (flat)=true := by decide +kernel

end Pencil

end LineSign
