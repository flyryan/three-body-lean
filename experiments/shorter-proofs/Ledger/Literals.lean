module

public import Ledger.Seventh
public import Lean.ToExpr

/-! # Materializing a witness as a literal Lean expression

These functions produce data only. Proofs must still check the proposed
data against the field and the cancellation equations in the kernel.
-/
@[expose] public section
namespace ThreeBody.Space
open Lean hiding Term
open Tidal.Shooting.Wave Tidal.Shooting.Wave.Sparse
namespace Tidal.Shooting.Reduce.Plan
namespace Literal

/-- Match the bounded-depth list notation of Lean 4.36 for closed terms. -/
def list (t : Expr) (es : List Expr) : Expr :=
  let cons := mkApp (mkConst ``List.cons [0]) t
  let nil := mkApp (mkConst ``List.nil [0]) t
  let ty := mkApp (mkConst ``List [0]) t
  let rec build : ℕ → List Expr → Expr → Expr
    | 0, xs, k => xs.foldr (mkApp2 cons) k
    | n+1, xs, k =>
      if xs.length < 8 then xs.foldr (mkApp2 cons) k
      else
        let i := xs.length / 2
        .letE `y ty (build n (xs.drop i) k) (build n (xs.take i) (.bvar 0)) true
  build (if es.length ≤ 32 then 0 else es.length) es nil

def atom (q : Term) : Expr :=
  let m := q.mode
  mkApp9 (mkConst ``term) (toExpr m.a) (toExpr m.b) (toExpr m.c) (toExpr m.d)
    (toExpr m.e) (toExpr m.k) (toExpr m.i.toNat) (toExpr q.coeff.num) (toExpr q.coeff.den)

def terms (q : Row) := list (mkConst ``Term) (q.data.map atom)

def band (b : Band) :=
  mkApp2 (mkConst ``entry) (toExpr b.order) (terms b.row)

def jet (s : Series) : Expr :=
  mkApp3 (mkConst ``tile) (toExpr (0:Int)) (toExpr (1:Nat))
    (list (mkConst ``Band) (s.data.map band))

def stripe (b : Stripe) : Expr :=
  let block := mkApp2 (mkConst ``Prod [0,0]) (mkConst ``Nat) (mkConst ``Row)
  let pair := mkApp2 (mkConst ``Prod.mk [0,0]) (mkConst ``Nat) (mkConst ``Row)
  let blocks := b.blocks.map fun (k,r) => mkApp2 pair (toExpr k) (mkApp (mkConst ``Row.mk) (terms r))
  mkApp2 (mkConst ``Stripe.mk) (toExpr b.index) (list block blocks)

def book (q : Ledger) := list (mkConst ``Stripe) (q.map stripe)

def leaf (n k w : ℕ) (c : Schedule) := [(n,k,w,c)]
def index := (layout leaf (· ++ ·) id).toArray

def cell (i : ℕ) : Option Parcel := do
  let (n,k,w,c) ← index[i]?
  return make Seven.conf Seven.rates (row proposal n k w) c

end Literal
end Tidal.Shooting.Reduce.Plan
end ThreeBody.Space
