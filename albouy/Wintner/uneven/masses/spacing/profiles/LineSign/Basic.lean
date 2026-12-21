module

public import LineSign.Regions

@[expose] public section
namespace LineSign

namespace Pencil
open Scheme
set_option maxHeartbeats 1900000
set_option maxRecDepth 3400

theorem plain_quad0 : Window.gate 96 12 Gates.plain (quad0)=true := by decide +kernel

theorem plain_negp : Window.gate 15 8 Gates.plain (-p)=true := by decide +kernel

theorem plain_t : Window.gate 11 8 Gates.plain (t)=true := by decide +kernel

theorem plain_a : Window.gate 16 8 Gates.plain (a)=true := by decide +kernel

theorem plain_negc : Window.gate 16 8 Gates.plain (-c)=true := by decide +kernel

theorem plain_r : Window.gate 25 8 Gates.plain (r)=true := by decide +kernel

theorem plain_l : Window.gate 35 10 Gates.plain (l)=true := by decide +kernel

theorem plain_n : Window.gate 37 10 Gates.plain (n)=true := by decide +kernel

theorem inner_negm_third : Window.gate 141 10 Gates.inner (-m.third)=true := by decide +kernel

theorem outer_negm_first : Window.gate 147 10 Gates.outer (-m.first)=true := by decide +kernel

theorem corner_negm_first : Window.gate 248 10 Gates.corner (-m.first)=true := by decide +kernel

end Pencil

end LineSign
