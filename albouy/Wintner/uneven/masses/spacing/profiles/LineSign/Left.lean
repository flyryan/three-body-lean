module

public import LineSign.Regions

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

theorem tip_q0s : Window.gate 345 12 Gates.tip (q0s)=true := by decide +kernel

theorem tip_q1s : Window.gate 338 12 Gates.tip (q1s)=true := by decide +kernel

theorem tip_quad2 : Window.gate 330 12 Gates.tip (quad2)=true := by decide +kernel

theorem tip_c0s : Window.gate 517 13 Gates.tip (c0s)=true := by decide +kernel

theorem tip_c1s : Window.gate 511 13 Gates.tip (c1s)=true := by decide +kernel

theorem tip_c2s : Window.gate 504 13 Gates.tip (c2s)=true := by decide +kernel

theorem tip_c3s : Window.gate 496 13 Gates.tip (c3s)=true := by decide +kernel

end Pencil

end LineSign
