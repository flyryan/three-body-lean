module

public import LineSign.Separation

@[expose] public section
namespace LineSign.Pencil

open Scheme

/-- A wrong upper bit, a nonzero term beyond the checked slots, or a small
digit budget must invalidate the test. -/
theorem arithmetic_controls :
    Window.gate 8 3 Gates.plain (u^2-u+1) = false ∧
    Window.gate 8 2 Gates.plain (1+v^2) = false ∧
    Window.gate 4 6 Gates.plain ((u+v)^4) = false ∧
    Window.gate 4 6 Gates.plain (u-u) = false ∧
    Window.gate 5 6 Gates.plain ((u+v)^4) = true := by decide +kernel

def blocked : Scheme := byRatio 1 (u-u) (u-u) (by
  intro x y
  simp only [Form.number_val,Nat.cast_one,one_mul])

theorem unsafe_controls :
    Window.gate 8 2 Gates.plain blocked = false ∧
    validate 38 Entry.point (p0+u) 1 = false ∧
    validate 38 Entry.tip q0 2 = false ∧
    validate 60 Entry.tau (-tu) p = false ∧
    validate 76 Entry.ma rays.next factor = false ∧
    Window.gate 37 10 Gates.plain (-n) = false := by decide +kernel

end LineSign.Pencil
