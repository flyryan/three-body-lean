module

public import Ledger.Schedule
public import ThreeBody.WaveSevenField

/-! # The price test for the order-seven expansion -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space
open Tidal.Shooting.Wave Tidal.Shooting.Wave.Sparse
namespace Tidal.Shooting.Reduce
namespace Plan

/-- Only the earlier checked field is needed. -/
def proposal : Series := Propose.make Seven.conf Seven.rates

def assembled : Piece Seven.conf Seven.rates :=
  layout (piece Seven.conf Seven.rates proposal) join reduce

def formula : Numerical.Formula := ⟨assembled.value,19/10^17⟩

def test : Bool := accepts assembled gravity 37 (19/10^17)

theorem price_of_test (h : test = true) : Priced Seven.conf formula :=
  bound (p := assembled) (cuts := gravity) (n := 37) Seven.dynamics Seven.degree h

end Plan
end Tidal.Shooting.Reduce
end ThreeBody.Space
