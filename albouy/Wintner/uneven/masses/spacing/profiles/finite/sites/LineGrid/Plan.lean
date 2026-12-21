module

public import LineSite.Volume
public import LineLanes.Batch

@[expose] public section
namespace LineGrid
noncomputable section
open scoped Matrix Classical
open LineSite


open LineLanes

/-! An equation is a sparse list of pairs (i + 16 j, coefficient).
Here 16 is strictly larger than the maximum first degree, even after
multiplication by a permitted monomial. -/

def fits (d e : ℕ) (p : Equation) : Bool :=
  p.all fun z=>z.1%16≤d && z.1/16≤e

def eval {R : Type} [CommRing R] (x y : R) : Equation → R
  | [] => 0
  | (k,w)::p => (w:R)*x^(k%16)*y^(k/16) + eval x y p

def sample (i : Fin 11) (j : Fin 6) :=
  let f:=observation (col i) (row j)
  (f 8,f 9,f 10)

def pointwise (n : ℕ) (p : Equation) :=
  ∀ (i : Fin 11) (j : Fin 6), observation (col i) (row j) n=eval (col i) (row j) p

def Certificate (n : ℕ) (p : Equation) :=
  n≤10 ∧ fits (2*(n-5)) (n-5) p=true ∧ pointwise n p

end

end LineGrid
