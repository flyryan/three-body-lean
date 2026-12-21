module

public import LineBridge.Weights

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open LineSign LineSign.Pencil


def gapTest := 47*Pencil.k-12*(Pencil.n+Pencil.l)

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 3400 in
theorem gapOk : Window.gate 102 11 Gates.plain gapTest=true := by decide +kernel

theorem strict_gap (h : 0<u) (d : 0<v) :
    12*(atPoint u v Pencil.n+atPoint u v Pencil.l)<47*atPoint u v Pencil.k := by
  have y:=Read.pos gapOk (Gates.positive h d)
  norm_num only [gapTest,Read.sub,Read.mul,Read.add,Read.number] at y
  exact sub_pos.mp y

end LineZero
