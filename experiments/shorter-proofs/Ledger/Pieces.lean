module

public import Ledger.Seventh

/-! # All order-seven parcels derive their own validity
The same subdivision supplies the indexed list and the complete sum.
No previous cell, view or price certificate is imported.
-/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Plan

def cells : List (Piece Seven.conf Seven.rates) :=
  layout (fun n k w c => [piece Seven.conf Seven.rates proposal n k w c]) (· ++ ·) id

theorem count : cells.length = 85 := by rfl

def block (i : Fin 85) : Piece Seven.conf Seven.rates :=
  cells[i.val]'(by rw [count]; exact i.isLt)

theorem all (i : Fin 85) : (block i).part.Good Seven.conf Seven.rates :=
  (block i).good

theorem combined : assembled.part.Good Seven.conf Seven.rates :=
  assembled.good

theorem represents : View assembled.part.dense assembled.value :=
  assembled.agrees

end ThreeBody.Space.Tidal.Shooting.Reduce.Plan
