import Ledger.Literals
import Lean.Environment

/- The checked public cells enter only as data read for comparison.
   The new expressions are constructed without importing any of them. -/
open Lean
namespace ThreeBody.Space.Tidal.Shooting.Reduce.Plan

def full (s : String) := Name.str `ThreeBody.Space.Tidal.Shooting.Reduce.Seven s

partial def plain : Expr → Expr
  | .letE n t a b d => .letE n.eraseMacroScopes (plain t) (plain a) (plain b) d
  | .app f x => .app (plain f) (plain x)
  | .proj n k b => .proj n k (plain b)
  | .mdata t e => .mdata t (plain e)
  | e => e

def comparison (d : System.FilePath) (moduleKey : String) (data : List (String × Expr)) : IO Unit := do
  let p := d / ("WaveSeven" ++ moduleKey ++ ".olean")
  let ds ← readModuleDataParts #[p,OLeanLevel.server.adjustFileName p,OLeanLevel.private.adjustFileName p]
  let some (m,_) := ds.back? | throw <| IO.userError "module unavailable"
  for (n,expected) in data do
    let some c := m.constants.find? (fun x => x.name == full n)
      | throw <| IO.userError s!"absent {n}"
    let some actual := c.value? | throw <| IO.userError s!"not a definition {n}"
    unless Expr.equal (plain actual) expected do
      throw <| IO.userError s!"expression difference at {n}"
    IO.println n

def nameAt (i : ℕ) := if i < 10 then s!"00{i}" else s!"0{i}"

def parcelExpr (i : ℕ) (a : Parcel) : Expr :=
  let field := mkConst ``Tidal.Shooting.Wave.Sparse.Jet.series
  let input := mkApp field (mkConst (full s!"linput{i}"))
  let dense := mkApp field (mkConst (full s!"lview{i}"))
  mkApp4 (mkConst ``Parcel.mk) input dense (Literal.book a.book) (toExpr a.cost)

structure Node where
  piece : Piece Seven.conf Seven.rates
  count : ℕ
  run : System.FilePath → ℕ → IO Unit

def output (n k w : ℕ) (c : Schedule) : Node :=
  let r := piece Seven.conf Seven.rates proposal n k w c
  ⟨r,1,fun d i => comparison d ("Cell" ++ nameAt i) [
    (s!"linput{i}",Literal.jet r.part.poly),
    (s!"lview{i}",Literal.jet r.value),
    (s!"part{i}",parcelExpr i r.part)]⟩

def both (p q : Node) : Node :=
  ⟨join p.piece q.piece,p.count+q.count,fun d i => p.run d i *> q.run d (i+p.count)⟩

def finalSum (p : Node) : Node :=
  let m := reduce p.piece
  ⟨m,p.count,fun d i => do
    p.run d i
    let s := s!"View{i}T{i+p.count-1}"
    comparison d s [("l"++s,Literal.jet m.value)]⟩

def check (d : System.FilePath) : IO Unit := do
  comparison d "Stack" [("gravity",Literal.book (force Seven.rates gravity))]
  let p := layout output both finalSum
  unless p.count == 85 do throw <| IO.userError "wrong cell count"
  p.run d 0

end ThreeBody.Space.Tidal.Shooting.Reduce.Plan

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "a directory of existing objects is required"
  ThreeBody.Space.Tidal.Shooting.Reduce.Plan.check path
