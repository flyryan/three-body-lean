module

public import LineJet.Machine

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

namespace Pattern
open Expr

def table (k : ℕ) : Row Expr :=
  match k with
  | 1 => triple (-atom 13) 0 0
  | 2 => triple (atom 43) (-atom 17) 0
  | 4 => triple (-atom 23) (-atom 29) 0
  | 8 => triple (atom 53) (atom 59) (-1)
  | 16 => triple (atom 61) (atom 67) (-atom 37)
  | 32 => triple (atom 71) (atom 73) (-atom 41)
  | 64 => triple (atom 79) (atom 83) (-atom 47)
  | 3 => triple (atom 89) (atom 97) (-atom 19)
  | 6 => triple (atom 101) (atom 103) (-atom 31)
  | 12 => triple (atom 107) (atom 109) (atom 113)
  | _ => triple 0 0 0

def problem (s c : Expr) : Plan :=
  ⟨atom 5,atom 7,s,c,atom 11,atom 13,table⟩

def level := problem 0 1
def half := problem 1 4
def high := problem 1 (rat 4 3)
def checked (p : Plan) (n : ℕ) (u : Expr) :=
  (target p n).ok && zeroTest (row p n-u)

def six := rat 2 3*atom 5
def flatSeven := atom 5*(rat 1 8*atom 7+rat 1 32*atom 37)
def seven := (atom 5)^2*(rat (-3) 5*atom 17+rat 1 60*atom 19) -
  atom 5*(rat 7 9*atom 7+rat 7 36*atom 37)

end Pattern

end LineJet
