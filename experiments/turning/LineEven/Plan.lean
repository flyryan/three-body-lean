module

public import LineEven.Volume
public import LineGrid.Plan

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open LineSite (col row)
open LineGrid (fits eval)


open LineLanes

def sample (i : Fin 11) (j : Fin 6) :=
  let f:=observation (col i) (row j)
  (f 8,f 9,f 10)

def pointwise (n : ℕ) (p : Equation) :=
  ∀ (i : Fin 11) (j : Fin 6), observation (col i) (row j) n=eval (col i) (row j) p

def Certificate (n : ℕ) (p : Equation) :=
  n≤10 ∧ fits (2*(n-5)) (n-5) p=true ∧ pointwise n p

end

end LineEven
